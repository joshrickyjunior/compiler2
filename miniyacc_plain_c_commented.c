/*
 * miniyacc_plain_c.c
 * -----------------
 * A compact LALR(1) parser generator.
 *
 * The program reads a yacc-like grammar and performs five major tasks:
 *
 *   1. Parse token declarations, precedence declarations and productions.
 *   2. Compute nullable and FIRST sets for the grammar symbols.
 *   3. Construct the canonical LR(0) item graph and propagate lookaheads
 *      to obtain LALR(1) states.
 *   4. Build and compress the ACTION and GOTO tables.
 *   5. Emit a C parser, including its tables and semantic-action switch.
 *
 * The generated parser uses ordinary C declarations and statements.  The
 * generator itself is written in portable C11.
 *
 * See LICENSE for copyright and license details.
 */
/* -------------------------------------------------------------------------
 * Standard library dependencies
 * ------------------------------------------------------------------------- */
#include <assert.h>
#include <ctype.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

/* -------------------------------------------------------------------------
 * Core types and symbol numbering
 * ------------------------------------------------------------------------- */
typedef int Sym;
typedef struct Rule Rule;
typedef struct TSet TSet;
typedef struct Info Info;
typedef struct Term Term;
typedef struct Item Item;
typedef struct Row Row;

/*
 * Symbols are integer IDs.  Terminals occupy [0, ntk), non-terminals start
 * at MaxTk, and S is the sentinel terminating a production's RHS.
 *
 * ACTION entries use positive values for shifts, zero for an empty slot,
 * and negative values for reductions.  Red() encodes/decodes a rule index
 * while reserving -1 for the explicit nonassociative-error action.
 */
#define S ((Sym) -1)
#define Red(n) (- (n + 2))
#define GetBit(s, n) ((s)[(n) / 32] & (1U << ((n) % 32)))
#define SetBit(s, n) ((s)[(n) / 32] |= (1U << ((n) % 32)))

enum {
    IdntSz = 64,
    MaxRhs = 32,
    MaxTk = 1000,
    MaxNt = 1000,
    MaxRl = 5000,
    MaxTm = 1000,

    TSetSz = (MaxTk+31)/32,
    Sym0 = MaxTk
};

/* One grammar production: lhs -> rhs, optionally followed by an action. */
struct Rule {
    Sym lhs;          /* Left-hand-side non-terminal. */
    Sym rhs[MaxRhs];  /* Right-hand side, terminated by S. */
    char *act;        /* User action, or NULL when no action is present. */
    int actln;        /* Source line on which the action begins. */
    int prec;         /* Effective precedence of this production. */
    int midpos;       /* RHS length before a desugared mid-rule action. */
    Sym *midrhs;      /* Copy of that prefix, used to type-check $n. */
};

/* Bit set of terminal IDs; used for FIRST and LR lookahead sets. */
struct TSet {
    unsigned t[TSetSz];
};

/* Metadata associated with a terminal or non-terminal symbol. */
struct Info {
    int nul;          /* Non-zero when the non-terminal can derive epsilon. */
    TSet fst;         /* FIRST set (only meaningful for non-terminals). */
    int prec;         /* Precedence level; zero means unspecified. */
    enum {
        ANone,
        ALeft,
        ARight,
        ANonassoc
    } assoc;          /* Associativity declared for a terminal. */
    char name[IdntSz];
    char type[IdntSz]; /* YYSTYPE union member selected for this symbol. */
    int iskw;         /* Non-zero when this terminal is declared as a keyword. */
};

/* LR item: a production with the dot at rhs[dot], plus lookaheads. */
struct Term {
    Rule *rule;
    int dot;
    TSet lk;
};

/* A parser state, represented as a sorted set of LR items. */
struct Item {
    int id;           /* State number assigned when tables are generated. */
    int nt;           /* Number of items in ts[]. */
    Term ts[MaxTm];
    Item **gtbl;      /* Transition table indexed by symbol ID. */
    int dirty;        /* Lookaheads changed; closure/transitions need revisiting. */
};

/* One uncompressed ACTION or GOTO row.  def is its chosen default value. */
struct Row {
    int def;
    int ndef;         /* Number of entries that are default/empty candidates. */
    int *t;           /* Dense row, indexed by token or state. */
};

/* -------------------------------------------------------------------------
 * Generator state
 * ------------------------------------------------------------------------- */
/* Diagnostic formats used when a grammar contains parser conflicts. */
char srs[] = "shift/reduce conflict state %d token %s\n";
char rrs[] = "reduce/reduce conflict state %d token %s\n";

/* Scratch state reused while computing GOTO transitions. */
Item i0;

/* Counts: rules, symbols, parser states and terminals, respectively. */
int nrl, nsy, nst, ntk;
Rule rs[MaxRl];             /* Productions, sorted by left-hand side. */
Info is[MaxTk + MaxNt];     /* Symbol names, types, precedence and FIRST sets. */
Item **st;                  /* LALR(1) states, sorted by item-set ordering. */
Row *as;                    /* ACTION table: [state][terminal]. */
Row *gs;                    /* GOTO table: [non-terminal][state]. */
Sym sstart;                 /* Start non-terminal selected by %start or first rule. */
Item *ini;                   /* Initial augmented start state. */
int doty;                     /* Non-zero when %union type checking is enabled. */

int srconf, rrconf;           /* Number of shift/reduce and reduce/reduce conflicts. */
int actsz;                    /* Number of used slots in the packed action array. */
Sym idtoks[MaxRhs];           /* Tokens that may stand for identifiers. */
int nidtoks = 0;
char lexfunc[IdntSz] = "yylex"; /* Lexer function named by %lexical. */
/* Displacement-compressed ACTION/GOTO tables. */
int *act;   /* Packed action values. */
int *chk;   /* Key stored at each packed slot; rejects false matches. */
int *adsp;  /* Per-state ACTION displacement. */
int *gdsp;  /* Per-non-terminal GOTO displacement. */

int lineno = 1;
char *srca;
FILE *fin;       /* Input grammar. */
FILE *fout;      /* Generated parser source. */
FILE *fgrm;      /* Optional state/conflict report (-v). */
FILE *fhdr;      /* Optional token/parser header (-d). */
FILE *fpro;      /* Temporary storage for the deferred %{ ... %} prologue. */
char *unioncode; /* Text of the deferred %union body. */

/* -------------------------------------------------------------------------
 * Allocation, diagnostics and small utility functions
 * ------------------------------------------------------------------------- */
/* Report a grammar/generator error with the current source line. */
void
die(char *s)
{
    fprintf(stderr, "%s (on line %d)\n", s, lineno);
    exit(1);
}

/* calloc wrapper: all generator-owned arrays begin zero-initialized. */
void *
yalloc(size_t n, size_t o)
{
    void *p;

    p = calloc(n, o);
    if (!p)
        die("out of memory");
    return p;
}

/* Sort productions by LHS; productions with the same LHS stay adjacent. */
int
rcmp(const void *a, const void *b)
{
    return ((Rule *)a)->lhs - ((Rule *)b)->lhs;
}

/* Find the first production whose left-hand side is lhs. */
Rule *
rfind(Sym lhs)
{
    Rule *r;
    Rule k;

    k.lhs = lhs;
    r = bsearch(&k, rs, nrl, sizeof *r, rcmp);
    if (r != 0)
        while (r > rs && r[-1].lhs == lhs)
            r--;
    return r;
}

/* Return the length of an RHS, stopping at its S sentinel. */
int
slen(Sym *l)
{
    int n;

    for (n=0; *l!=S; n++, l++);
    return n;
}

/* Clear a terminal bit set. */
void
tszero(TSet *ts)
{
    memset(ts, 0, sizeof *ts);
}

/* Union tsb into tsa; return non-zero only if tsa changed. */
int
tsunion(TSet *tsa, TSet *tsb)
{
    int n;
    unsigned *a, *b, c, t;

    c = 0;
    a = tsa->t;
    b = tsb->t;
    n = (31+ntk)/32;
    while (n-- > 0) {
        t = *a;
        *a |= *b++;
        c |= t ^ *a++;
    }
    return !!c;
}

/* Add FIRST(sequence) to ts; last supplies lookaheads after epsilon. */
void
first(TSet *ts, Sym *stnc, TSet *last)
{
    Sym f;

    f = stnc[0];
    if (f == S) {
        if (last)
            tsunion(ts, last);
        return;
    }
    if (f < ntk) {
        SetBit(ts->t, f);
        return;
    }
    if (is[f].nul)
        first(ts, stnc+1, last);
    tsunion(ts, &is[f].fst);
}

/* Compute nullable and FIRST information to a fixed point. */
void
ginit()
{
    int chg;
    Rule *r;
    Info *i;
    Sym *s;
    TSet ts;

    /* FIRST and nullable sets depend on one another.  Revisit every rule
     * until a complete pass adds no new information. */
    do {
        chg = 0;
        for (r=rs; r-rs<nrl; r++) {
            i = &is[r->lhs];
            for (s=r->rhs; *s!=S; s++)
                if (!is[*s].nul)
                    goto nonul;
            chg |= i->nul == 0;
            i->nul = 1;
nonul:
            tszero(&ts);
            first(&ts, r->rhs, 0);
            chg |= tsunion(&i->fst, &ts);
        }
    } while (chg);
}

/* -------------------------------------------------------------------------
 * LALR(1) item-set construction
 * ------------------------------------------------------------------------- */
/* Compare two LR items by production, then by dot position. */
int
tcmp(Term *a, Term *b)
{
    int c;

    c = a->rule - b->rule;
    if (c==0)
        c = a->dot - b->dot;
    return c;
}

/* qsort adapter for LR item comparison. */
int
tcmpv(const void *a, const void *b)
{
    return tcmp((Term *)a, (Term *)b);
}

/* Compute closure(i), propagating lookaheads through non-terminals. */
void
iclose(Item *i)
{
    int smap[MaxNt];
    Rule *r;
    Term *t, t1;
    Sym s, *rem;
    int chg, n, m;

    t1.dot = 0;
    memset(smap, 0, sizeof smap);
    for (n=0; n<i->nt; n++) {
        t = &i->ts[n];
        s = t->rule->lhs-Sym0;
        if (t->dot==0)
            if (smap[s]==0)
                smap[s] = n;
    }
    /* Closure is a fixed-point computation: newly added items can in turn
     * introduce more items and can enlarge existing lookahead sets. */
    do {
        chg = 0;
        for (n=0; n<i->nt; n++) {
            t = &i->ts[n];
            rem = &t->rule->rhs[t->dot];
            s = *rem++;
            if (s < Sym0 || s == S)
                continue;
            r = rfind(s);
            if (!r)
                die("some non-terminals are not defined");
            tszero(&t1.lk);
            first(&t1.lk, rem, &t->lk);
            m = smap[s-Sym0];
            if (m)
                for (; r-rs<nrl && r->lhs==s; r++, m++)
                    chg |= tsunion(&i->ts[m].lk, &t1.lk);
            else {
                m = i->nt;
                smap[s-Sym0] = m;
                for (; r-rs<nrl && r->lhs==s; r++, m++) {
                    if (m>=MaxTm)
                        die("too many terms in item");
                    t1.rule = r;
                    i->ts[m] = t1;
                }
                i->nt = m;
                chg = 1;
            }
        }
    } while (chg);
}

/* Compute the kernel reached from state i by consuming symbol s. */
void
igoto(Item *i, Sym s)
{
    Term *t, *t1;
    int n;

    i0.nt = 0;
    for (n=0, t=i->ts; n<i->nt; n++, t++) {
        if (t->rule->rhs[t->dot] != s)
            continue;
        t1 = &i0.ts[i0.nt++];
        *t1 = *t;
        t1->dot++;
    }
    qsort(i0.ts, i0.nt, sizeof i0.ts[0], tcmpv);
}

/* Order item sets; kernel items determine state identity. */
int
icmp(Item *a, Item *b)
{
    Term *ta, *tb, *ma, *mb;
    int c;

    ta = a->ts;
    tb = b->ts;
    ma = ta+a->nt;
    mb = tb+b->nt;
    for (;;) {
        if (ta==ma || ta->dot==0)
            return -(tb<mb && tb->dot);
        if (tb==mb || tb->dot==0)
            return +(ta<ma && ta->dot);
        if ((c=tcmp(ta++, tb++)))
            return c;
    }
}

/* Intern a state, merging lookaheads when an equivalent state exists. */
int
stadd(Item **pi)
{
    Item *i, *i1;
    int lo, hi, mid, n, chg;

    /* http://www.iq0.com/duffgram/bsearch.c */
    i = *pi;
    lo = 0;
    hi = nst - 1;
    if (hi<0 || icmp(i, st[hi])>0)
        hi++;
    else if (icmp(i, st[lo])<=0)
        hi = lo;
    else
        while (hi-lo!=1) {
            mid = (lo+hi)/2;
            if (icmp(st[mid], i)<0)
                lo = mid;
            else
                hi = mid;
        }
    if (hi<nst && icmp(st[hi], i)==0) {
        chg = 0;
        i1 = st[hi];
        for (n=0; n<i->nt; n++)
            chg |= tsunion(&i1->ts[n].lk, &i->ts[n].lk);
        i1->dirty |= chg;
        *pi = i1;
        return chg;
    } else {
        st = realloc(st, ++nst * sizeof st[0]);
        if (!st)
            die("out of memory");
        memmove(&st[hi+1], &st[hi], (nst-1 - hi) * sizeof st[0]);
        i->gtbl = yalloc(nsy, sizeof i->gtbl[0]);
        i->dirty = 1;
        i1 = yalloc(1, sizeof *i1);
        *i1 = *i;
        *pi = st[hi] = i1;
        return 1;
    }
}

/* Enumerate the reachable LALR states and their symbol transitions. */
void
stgen()
{
    Sym s;
    Rule *r;
    Item *i, *i1;
    Term tini;
    int n, chg;

    ini = &i0;
    r = rfind(Sym0);
    tini.rule = r;
    tini.dot = 0;
    tszero(&tini.lk);
    SetBit(tini.lk.t, 0);
    i0.nt = 0;
    i0.ts[i0.nt++] = tini;
    stadd(&ini);
    do {
        chg = 0;
        for (n=0; n<nst; n++) {
            i = st[n];
            if (!i->dirty)
                continue;
            i->dirty = 0;
            iclose(i);
            for (s=0; s<nsy; s++) {
                igoto(i, s);
                i1 = &i0;
                if (!i1->nt) {
                    i->gtbl[s] = 0;
                    continue;
                }
                chg |= stadd(&i1);
                i->gtbl[s] = i1;
            }
        }
    } while (chg);
}

/* -------------------------------------------------------------------------
 * ACTION/GOTO table construction
 * ------------------------------------------------------------------------- */
/* Resolve shift/reduce conflicts using precedence and associativity. */
int
resolve(Rule *r, Sym s, int st)
{
    if (!r->prec || !is[s].prec) {
conflict:
        if (fgrm)
            fprintf(fgrm, srs, st, is[s].name);
        srconf++;
        return ARight;
    }
    if (r->prec==is[s].prec) {
        if (is[s].assoc == ANone)
            goto conflict;
        return is[s].assoc;
    } else
        if (r->prec<is[s].prec)
            return ARight;
        else
            return ALeft;
}

/* Add the shift or reduction implied by one item to an ACTION row. */
void
tblset(int *tbl, Item *i, Term *t)
{
    int act;
    Sym s;

    s = t->rule->rhs[t->dot];
    if (s!=S) {
        /* shift */
        if (s>=ntk || tbl[s]==-1)
            return;
        assert(i->gtbl[s]);
        act = ARight;
        if (tbl[s] && tbl[s] != i->gtbl[s]->id) {
            assert(tbl[s]<=0);
            act = resolve(&rs[Red(tbl[s])], s, i->id-1);
        }
        switch (act) {
            case ARight:
                tbl[s] = i->gtbl[s]->id;
                break;
            case ANonassoc:
                tbl[s] = -1;
                break;
        }
    } else
        /* reduce */
        for (s=0; s<ntk; s++) {
            if (!GetBit(t->lk.t, s))
                continue;
            /* default to shift if conflict occurs */
            if (!tbl[s])
                act = ALeft;
            else if (tbl[s]<0) {
                if (fgrm)
                    fprintf(fgrm, rrs, i->id-1, is[s].name);
                rrconf++;
                act = ARight;
            } else
                act = resolve(t->rule, s, i->id-1);
            switch (act) {
                case ALeft:
                    tbl[s] = Red(t->rule-rs);
                    break;
                case ANonassoc:
                    tbl[s] = -1;
                    break;
            }
        }
}

/* Select a frequent default entry and remove it from the dense row. */
void
setdef(Row *r, int w, int top)
{
    int n, m, x, cnt, def, max;

    max = 0;
    def = -1;
    r->ndef = 0;
    for (n=0; n<w; n++) {
        x = r->t[n];
        if (x==0)
            r->ndef++;
        if (x>=top || x==0)
            continue;
        cnt = 1;
        for (m=n+1; m<w; m++)
            if (r->t[m]==x)
                cnt++;
        if (cnt>max) {
            def = x;
            max = cnt;
        }
    }
    r->def = def;
    if (max!=0)
        /* zero out the most frequent entry */
        for (n=0; n<w; n++)
            if (r->t[n]==def) {
                r->t[n] = 0;
                r->ndef++;
            }
}

/* Convert state transitions and completed items into dense table rows. */
void
tblgen()
{
    Row *r;
    Item *i;
    int n, m;

    for (n=0; n<nst; n++)
        st[n]->id = n+1;
    as = yalloc(nst, sizeof as[0]);
    gs = yalloc(nsy-MaxTk, sizeof gs[0]);
    /* fill action table */
    for (n=0; n<nst; n++) {
        r = &as[n];
        r->t = yalloc(ntk, sizeof r->t[0]);
        for (i=st[n], m=0; m<i->nt; m++)
            tblset(r->t, i, &i->ts[m]);
        setdef(r, ntk, -1);
        r->def = Red(r->def); /* Red(-1) == -1 */
    }
    /* fill goto table */
    for (n=MaxTk; n<nsy; n++) {
        r = &gs[n-MaxTk];
        r->t = yalloc(nst, sizeof r->t[0]);
        for (m=0; m<nst; m++)
            if (st[m]->gtbl[n])
                r->t[m] = st[m]->gtbl[n]->id;
        setdef(r, nst, nst+1);
    }
}

/* Place the densest rows first during displacement packing. */
int
prcmp(const void *a, const void *b)
{
    return (*(Row **)a)->ndef - (*(Row **)b)->ndef;
}

/* Pack ACTION and GOTO rows into shared arrays with displacement checks. */
void
actgen()
{
    Row **o, *r;
    int n, m, t, dsp, nnt;

    actsz = 0;
    o = yalloc(nst+nsy, sizeof o[0]);
    act = yalloc(nst*nsy, sizeof act[0]);
    chk = yalloc(nst*nsy, sizeof chk[0]);
    adsp = yalloc(nst, sizeof adsp[0]);
    for (n=0; n<nst*nsy; n++)
        chk[n] = -1;
    /* Pack ACTION rows.  Rows with fewer empty/default entries are handled
     * first, which generally makes it easier to reuse occupied table slots. */
    for (n=0; n<nst; n++)
        o[n] = &as[n];
    qsort(o, nst, sizeof o[0], prcmp);
    for (n=0; n<nst; n++) {
        r = o[n];
        dsp = 0;
        for (m=0; m<ntk && r->t[m]==0; m++)
            dsp--;
retrya:
        /* The invariant here is even
         * trickier than it looks.
         */
        for (t=0; t<ntk; t++)
            if ((m=dsp+t)>=0 && chk[m]>=0)
                if ((r->t[t] && (chk[m]!=t || act[m]!=r->t[t]))
                        || (!r->t[t] && chk[m]==t)) {
                    dsp++;
                    goto retrya;
                }
        adsp[r-as] = dsp;
        for (t=0; t<ntk; t++)
            if (r->t[t]) {
                chk[dsp+t] = t;
                act[dsp+t] = r->t[t];
                if (dsp+t>=actsz)
                    actsz = dsp+t+1;
            }
    }
    /* Pack GOTO rows into the same value/check arrays.  The check value
     * stores a symbol key distinct from terminal keys. */
    nnt = nsy-MaxTk;
    gdsp = yalloc(nnt, sizeof gdsp[0]);
    for (n=0; n<nnt; n++)
        o[n] = &gs[n];
    qsort(o, nnt, sizeof o[0], prcmp);
    for (n=0; n<nnt; n++) {
        r = o[n];
        dsp = 0;
        for (m=0; m<nst && r->t[m]==0; m++)
            dsp--;
retryg:
        for (t=m; t<nst; t++)
            if (chk[dsp+t]>=0 && r->t[t]) {
                dsp++;
                goto retryg;
            }
        gdsp[r-gs] = dsp;
        for (t=m; t<nst; t++)
            if (r->t[t]) {
                chk[dsp+t] = ntk+(r-gs);
                act[dsp+t] = r->t[t];
                if (dsp+t>=actsz)
                    actsz = dsp+t+1;
            }
    }
    free(o);
}

/* -------------------------------------------------------------------------
 * C source and parser-table emission
 * ------------------------------------------------------------------------- */
/* Emit one integer table as a C short array. */
void
aout(char *name, int *t, int n)
{
    int i;

    fprintf(fout, "short %s[] = {", name);
    for (i=0; i<n; i++) {
        if (i % 10 == 0)
            fprintf(fout, "\n");
        fprintf(fout, "%4d", t[i]);
        if (i != n-1)
            fprintf(fout, ",");
    }
    fprintf(fout, "\n};\n");
}

/* Emit named tokens as ordinary C enum constants. */
void
tokout(FILE *f)
{
    int n, value, any;

    value = 128;
    any = 0;
    for (n=1; n<ntk; n++) {
        if (is[n].name[0]=='\'')
            continue;
        if (!any)
            fputs("enum {\n", f);
        fprintf(f, "\t%s = %d,\n", is[n].name, value++);
        any = 1;
    }
    if (any)
        fputs("};\n\n", f);
}

/* Emit the YYSTYPE declaration needed before the user prologue. */
void
typeforward(FILE *f)
{
    if (doty)
        fputs("typedef union YYSTYPE YYSTYPE;\n", f);
    else
        fputs("typedef int YYSTYPE;\n", f);
}

/* Emit YYSTYPE's complete declaration into the optional header. */
void
typeout(FILE *f)
{
    if (doty)
        fprintf(f, "typedef union YYSTYPE %s YYSTYPE;\n", unioncode);
    else
        fputs("typedef int YYSTYPE;\n", f);
}

/* Emit the %union body into the generated parser source. */
void
typebody(FILE *f)
{
    if (doty)
        fprintf(f, "union YYSTYPE %s;\n", unioncode);
}

/* Copy the saved %{ ... %} block into the parser after token enums. */
void
prologout()
{
    int c;

    rewind(fpro);
    while ((c=fgetc(fpro))!=EOF)
        fputc(c, fout);
    fputc('\n', fout);
    fclose(fpro);
    fpro = 0;
}

/* Emit symbol declarations, compressed tables and parser metadata. */
void
tblout()
{
    int *o, n, m;

    tokout(fout);
    if (fhdr)
        tokout(fhdr);
    typeforward(fout);
    if (fhdr)
        typeout(fhdr);
    prologout();
    typebody(fout);
    fprintf(fout, "extern int %s(void);\n", lexfunc);
    if (fhdr)
        fprintf(fhdr, "extern int %s(void);\n", lexfunc);
    fprintf(fout, "short yyini = %d;\n", ini->id-1);
    fprintf(fout, "short yyntoks = %d;\n", ntk);
    o = yalloc(nrl+nst+nsy, sizeof o[0]);
    for (n=0; n<nrl; n++)
        o[n] = slen(rs[n].rhs);
    aout("yyr1", o, nrl);
    for (n=0; n<nrl; n++)
        o[n] = rs[n].lhs-MaxTk;
    aout("yyr2", o, nrl);
    for (n=0; n<nst; n++)
        o[n] = as[n].def;
    aout("yyadef", o, nst);
    for (n=0; n<nsy-MaxTk; n++) {
        o[n] = gs[n].def;
        assert(o[n]>0 || o[n]==-1);
        if (o[n]>0)
            o[n]--;
    }
    aout("yygdef", o, nsy-MaxTk);
    aout("yyadsp", adsp, nst);
    aout("yygdsp", gdsp, nsy-MaxTk);
    for (n=0; n<actsz; n++)
        if (act[n]>=0)
            act[n]--;
    aout("yyact", act, actsz);
    aout("yychk", chk, actsz);
    for (n=0; n<128; n++) {
        o[n] = 0;
        for (m=0; m<ntk; m++)
            if (is[m].name[0]=='\'')
                if (is[m].name[1]==n)
                    assert(!o[n]), o[n] = m;
    }
    m = 128;
    for (n=1; n<ntk; n++) {
        if (is[n].name[0]=='\'')
            continue;
        o[m++] = n;
    }
    aout("yytrns", o, m);
    /* Emit the keyword/identifier fallback metadata used by the parser
     * runtime when a keyword is also valid as an identifier in context. */
    //if (nidtoks > 0) {
    {
        int i;
        fprintf(fout, "static short yyidtoks[%d] = {",
                nidtoks ? nidtoks : 1);
        if (nidtoks == 0)
            fputc('0', fout);
        for (i=0; i<nidtoks; i++)
            fprintf(fout, "%s%d", i?",":"", idtoks[i]);
        fprintf(fout, "};\n");
        fprintf(fout, "static int yyidtokn = %d;\n", nidtoks);
        for (n=0; n<ntk; n++) {
            if (is[n].iskw)
                o[n] = 1; /* explicitly marked */
            else if (n == 0)
                o[n] = 0; /* $ end token */
            else if (is[n].name[0] == '\'')
                o[n] = 0; /* character literal */
            else {
                /* check if this token is one of the id tokens */
                int isid = 0;
                for (i=0; i<nidtoks; i++)
                    if (n == idtoks[i]) { isid = 1; break; }
                o[n] = isid ? 0 : 1; /* id tokens not eligible */
            }
        }
        aout("yykw", o, ntk);
    }
    /* emit token name table for error messages */
    fprintf(fout, "static const char *yytokn[] = {\n");
    for (n=0; n<ntk; n++) {
        if (is[n].name[0])
            fprintf(fout, "\t\"%s\",\n", is[n].name);
        else
            fprintf(fout, "\t\"$end\",\n");
    }
    fprintf(fout, "};\n");
    if (fhdr) {
        fputs("int yyparse(void);\n", fhdr);
        fputs("extern YYSTYPE yylval;\n", fhdr);
        fputs("#endif\n", fhdr);
    }
    free(o);
}

/* Write productions, LR states and actions to the optional report. */
void
stdump()
{
    Term *t;
    Sym *s1;
    int n, m, d, act;
    Rule *r;
    Row *ar;

    if (!fgrm)
        return;
    for (r=rs; r-rs<nrl; r++) {
        fprintf(fgrm, "\n%03d: %s ->", (int)(r-rs), is[r->lhs].name);
        for (s1=r->rhs; *s1!=S; s1++)
            fprintf(fgrm, " %s", is[*s1].name);
    }
    fprintf(fgrm, "\n");
    for (m=0; m<nst; m++) {
        fprintf(fgrm, "\nState %d:\n", m);
        for (t=st[m]->ts; t-st[m]->ts<st[m]->nt; t++) {
            r = t->rule;
            d = t->dot;
            if (d==0 && t!=st[m]->ts)
                continue;
            fprintf(fgrm, "  %s ->", is[r->lhs].name);
            for (s1=r->rhs; *s1!=S; s1++, d--)
                fprintf(fgrm, " %s%s", d ? "" : ". ", is[*s1].name);
            if (!d)
                fprintf(fgrm, " .");
            fprintf(fgrm, "\n");
        }
        fprintf(fgrm, "\n");
        ar = &as[m];
        for (n=0; n<ntk; n++) {
            act = ar->t[n];
            if (!act)
                continue;
            if (act==-1)
                fprintf(fgrm, "  %s error (nonassoc)\n", is[n].name);
            else if (act<0)
                fprintf(fgrm, "  %s reduce with rule %d\n", is[n].name, Red(act));
            else
                fprintf(fgrm, "  %s shift and go to %d\n", is[n].name, act-1);
        }
        if (ar->def != -1)
            fprintf(fgrm, "  * reduce with rule %d\n", ar->def);
    }
}

/* -------------------------------------------------------------------------
 * Grammar-file lexer
 * ------------------------------------------------------------------------- */
enum {
    TIdnt,
    TTokchr, /* 'c' */
    TPP, /* %% */
    TLL, /* %{ */
    TLangle, /* < */
    TRangle, /* > */
    TSemi, /* ; */
    TBar, /* | */
    TColon, /* : */
    TLBrack, /* { */
    TUnion,
    TType,
    TToken,
    TRight,
    TLeft,
    TNonassoc,
    TPrec,
    TStart,
    TKeyword, /* %keyword */
    TIdentifier, /* %identifier */
    TLexical, /* %lexical */
    TEof
};

struct {
    char *name;
    int tok;
} words[] = {
    { "%%", TPP },
    { "%union", TUnion },
    { "%type", TType },
    { "%token", TToken },
    { "%right", TRight },
    { "%left", TLeft },
    { "%nonassoc", TNonassoc },
    { "%prec", TPrec },
    { "%start", TStart },
    { "%keyword", TKeyword },
    { "%identifier", TIdentifier },
    { "%lexical", TLexical },
    { 0, 0 }
};

char idnt[IdntSz];

/* -------------------------------------------------------------------------
 * Grammar-file lexer implementation
 * ------------------------------------------------------------------------- */
/* Return true when c may occur inside a grammar identifier. */
int
istok(int c)
{
    return isalnum(c) || c=='_' || c=='%' || c=='.';
}

/* Read the next grammar token, skipping whitespace and C comments. */
int
nexttk()
{
    char stm[4][4] = {
        {0,4,1,4},
        {5,5,5,2}, /* '/' */
        {2,2,2,3}, /* '/' '*' */
        {2,2,0,3}  /* '/' '*' ... '*' */
    };
    int st, n;
    char c, *p;

    for (st=0; st<4;)
        switch (c=fgetc(fin)) {
            default:
                if (c=='\n')
                    lineno++;
                st = stm[st][!isspace(c)];
                break;
            case '/': st = stm[st][2]; break;
            case '*': st = stm[st][3]; break;
            case EOF: return TEof;
        }
    if (st==5)
        die("invalid token");
    switch (c) {
        case '<':
            return TLangle;
        case '>':
            return TRangle;
        case ';':
            return TSemi;
        case '|':
            return TBar;
        case ':':
            return TColon;
        case '{':
            return TLBrack;
        case '\'':
            idnt[0] = '\'';
            idnt[1] = fgetc(fin);
            idnt[2] = '\'';
            idnt[3] = 0;
            if (fgetc(fin)!='\'')
                die("syntax error, invalid char token");
            return TTokchr;
    }
    p = idnt;
    while (istok(c)) {
        *p++ = c;
        if (p-idnt >= IdntSz-1)
            die("identifier too long");
        c = fgetc(fin);
    }
    if (p==idnt)
        die("invalid token");
    *p = 0;
    if (strcmp(idnt, "%")==0)
        if (c=='{')
            return TLL;
    ungetc(c, fin);
    for (n=0; words[n].name; n++)
        if (strcmp(idnt, words[n].name) == 0)
            return words[n].tok;
    return TIdnt;
}

/* Read a balanced {...} block, ignoring braces inside strings/comments. */
char *
cpycode()
{
    int c, nest, in, len, pos;
    int cmtblk;
    int cmtln;
    char *s;

    len = 64;
    s = yalloc(len+1, 1);
    s[0] = '{';
    pos = 1;
    nest = 1;
    in = 0;
    cmtblk = 0;
    cmtln = 0;

    while (nest) {
        c = fgetc(fin);
        if (c == EOF)
            die("syntax error, unclosed code block");
        if (c == '\n') {
            lineno++;
            cmtln = 0;
        }
        if (cmtblk) {
            if (c == '*' && pos>0 && s[pos-1] != '/') {
                /* potential end: peek for / */
                if (pos>=len)
                    if (!(s=realloc(s, len=2*len+1)))
                        die("out of memory");
                s[pos++] = c;
                c = fgetc(fin);
                if (c == EOF)
                    die("syntax error, unclosed code block");
                if (c == '/')
                    cmtblk = 0;
            }
        } else if (cmtln) {
            /* skip until newline (already handled above) */
        } else if (in) {
            if (c == in && s[pos-1] != '\\')
                in = 0;
        } else {
            if (c == '/' && pos>0) {
                int c2 = fgetc(fin);
                if (c2 == '*') {
                    cmtblk = 1;
                    if (pos>=len)
                        if (!(s=realloc(s, len=2*len+1)))
                            die("out of memory");
                    s[pos++] = c;
                    c = c2;
                } else if (c2 == '/') {
                    cmtln = 1;
                    if (pos>=len)
                        if (!(s=realloc(s, len=2*len+1)))
                            die("out of memory");
                    s[pos++] = c;
                    c = c2;
                } else {
                    ungetc(c2, fin);
                }
            }
            if (c == '"' || c == '\'')
                in = c;
            if (c == '{')
                nest++;
            if (c == '}')
                nest--;
        }
        if (pos>=len)
            if (!(s=realloc(s, len=2*len+1)))
                die("out of memory");
        s[pos++] = c;
    }
    s[pos] = 0;
    return s;
}

/* -------------------------------------------------------------------------
 * Grammar declarations and productions
 * ------------------------------------------------------------------------- */
/* Parse an optional <union_member> tag before a declaration. */
int
gettype(char *type)
{
    int tk;

    tk = nexttk();
    if (tk==TLangle) {
        if (nexttk()!=TIdnt)
            die("syntax error, ident expected after <");
        strcpy(type, idnt);
        if (nexttk()!=TRangle)
            die("syntax error, unclosed <");
        return nexttk();
    } else {
        type[0] = 0;
        return tk;
    }
}

/* Look up a symbol name; optionally create a non-terminal. */
Sym
findsy(char *name, int add)
{
    int n;

    for (n=0; n<nsy; n++) {
        if (n == ntk) {
            if (name[0]=='\'') {
                if (ntk>=MaxTk)
                    die("too many tokens");
                ntk++;
                strcpy(is[n].name, name);
                return n;
            }
            n = MaxTk;
        }
        if (strcmp(is[n].name, name)==0)
            return n;
    }
    if (add) {
        if (nsy>=MaxTk+MaxNt)
            die("too many non-terminals");
        strcpy(is[nsy].name, name);
        return nsy++;
    } else
        return nsy;
}

/* Parse declarations up to the first %% delimiter. */
void
getdecls()
{
    int tk, prec, p, a, c, c1, n;
    Info *si;
    char type[IdntSz];

    strcpy(is[0].name, "$");
    ntk = 1;
    strcpy(is[Sym0].name, "@start");
    nsy = MaxTk+1;
    sstart = S;
    prec = 0;
    tk = nexttk();
    for (;;)
        switch (tk) {
            case TStart:
                tk = nexttk();
                if (tk!=TIdnt)
                    die("syntax error, ident expected after %start");
                sstart = findsy(idnt, 1);
                if (sstart<ntk)
                    die("%start cannot specify a token");
                tk = nexttk();
                break;
            case TUnion:
                tk = nexttk();
                if (tk!=TLBrack)
                    die("syntax error, { expected after %union");
                if (doty)
                    die("only one %union declaration is allowed");
                unioncode = cpycode();
                doty = 1;
                tk = nexttk();
                break;
            case TLeft:
                p = ++prec;
                a = ALeft;
                goto addtoks;
            case TRight:
                p = ++prec;
                a = ARight;
                goto addtoks;
            case TNonassoc:
                p = ++prec;
                a = ANonassoc;
                goto addtoks;
            case TKeyword:
                /* like %token but marks tokens as keywords */
                p = 0;
                a = ANone;
                tk = gettype(type);
                while (tk==TIdnt || tk==TTokchr) {
                    si = 0;
                    n = findsy(idnt, 0);
                    if (n>=MaxTk && n<nsy)
                        die("non-terminal redeclared as token");
                    if (n==nsy) {
                        if (ntk>=MaxTk)
                            die("too many tokens");
                        n = ntk++;
                    }
                    si = &is[n];
                    strcpy(si->name, idnt);
                    strcpy(si->type, type);
                    si->prec = p;
                    si->assoc = a;
                    si->iskw = 1;
                    tk = nexttk();
                }
                break;
            case TIdentifier:
                /* %identifier <token1> [token2] ... */
                tk = nexttk();
                if (tk!=TIdnt)
                    die("syntax error, ident expected after %identifier");
                while (tk==TIdnt) {
                    n = findsy(idnt, 0);
                    if (n>=nsy)
                        die("unknown token in %identifier");
                    if (n>=ntk)
                        die("%identifier must name a token, not a non-terminal");
                    if (nidtoks>=MaxRhs)
                        die("too many identifier tokens");
                    idtoks[nidtoks++] = n;
                    tk = nexttk();
                }
                break;
            case TLexical:
                /* %lexical <function_name> */
                tk = nexttk();
                if (tk!=TIdnt)
                    die("syntax error, ident expected after %lexical");
                strcpy(lexfunc, idnt);
                tk = nexttk();
                break;
            case TToken:
                p = 0;
                a = ANone;
addtoks:
                tk = gettype(type);
                while (tk==TIdnt || tk==TTokchr) {
                    si = 0;
                    n = findsy(idnt, 0);
                    if (n>=MaxTk && n<nsy)
                        die("non-terminal redeclared as token");
                    if (n==nsy) {
                        if (ntk>=MaxTk)
                            die("too many tokens");
                        n = ntk++;
                    }
                    si = &is[n];
                    strcpy(si->name, idnt);
                    strcpy(si->type, type);
                    si->prec = p;
                    si->assoc = a;
                    tk = nexttk();
                }
                break;
            case TType:
                tk = gettype(type);
                if (type[0]==0)
                    die("syntax error, type expected");
                while (tk==TIdnt) {
                    si = 0;
                    n = findsy(idnt, 1);
                    if (n<ntk)
                        die("token redeclared as non-terminal");
                    if (n==nsy) {
                        nsy++;
                    }
                    si = &is[n];
                    strcpy(si->name, idnt);
                    strcpy(si->type, type);
                    tk = nexttk();
                }
                break;
            case TLL:
                for (;;) {
                    c = fgetc(fin);
                    if (c == EOF)
                        die("syntax error, unclosed %{");
                    if (c == '%') {
                        c1 = fgetc(fin);
                        if (c1 == '}') {
                            fputc('\n', fpro);
                            break;
                        }
                        ungetc(c1, fin);
                    }
                    if (c == '\n')
                        lineno++;
                    fputc(c, fpro);
                }
                tk = nexttk();
                break;
            case TPP:
                return;
            case TEof:
                die("syntax error, unfinished declarations");
                break;
            default:
                die("syntax error, declaration expected");
        }
}

/* Parse productions and synthesize the augmented start production. */
void
getgram()
{
    extern char *retcode;
    int tk;
    Sym hd, *p, s;
    Rule *r;
    int midcnt = 0; /* counter for anonymous mid-rule nonterminals */

    for (;;) {
        tk = nexttk();
        if (tk==TPP || tk==TEof) {
            if (sstart==S)
                die("syntax error, empty grammar");
            r = &rs[nrl++];
            r->lhs = Sym0;
            r->rhs[0] = sstart;
            r->rhs[1] = 0;
            r->rhs[2] = S;
            r->act = retcode;
            qsort(rs, nrl, sizeof rs[0], rcmp);
            return;
        }
        if (tk!=TIdnt)
            die("syntax error, production rule expected");
        if (nexttk()!=TColon)
            die("syntax error, colon expected after production's head");
        hd = findsy(idnt, 1);
        if (sstart==S)
            sstart = hd;
        do {
            if (nrl>=MaxRl-1)
                die("too many rules");
            r = &rs[nrl++];
            r->lhs = hd;
            r->act = 0;
            p = r->rhs;
            tk = nexttk();
rhsloop:
            while (tk==TIdnt || tk==TTokchr || tk==TPrec) {
                if (tk==TPrec) {
                    tk = nexttk();
                    if (tk!=TIdnt
                            || (s=findsy(idnt, 0))>=ntk)
                        die("token expected after %prec");
                    r->prec = is[s].prec;
                    tk = nexttk();
                    continue;
                }
                s = findsy(idnt, 1);
                *p++ = s;
                if (s<ntk && is[s].prec>0)
                    r->prec = is[s].prec;
                if (p-r->rhs >= MaxRhs-1)
                    die("production rule too long");
                tk = nexttk();
            }
            if (tk==TLBrack) {
                char *actcode;
                int actln;

                actln = lineno;
                actcode = cpycode();
                tk = nexttk();
                if (tk==TIdnt || tk==TTokchr
                        || tk==TPrec || tk==TLBrack) {
                    /* Mid-rule action: desugar
                     * into @@N -> { action }
                     * and insert @@N into RHS. */
                    char mname[IdntSz];
                    Rule *mr;

                    snprintf(mname, sizeof mname,
                            "@@%d", ++midcnt);
                    s = findsy(mname, 1);
                    if (nrl>=MaxRl-1)
                        die("too many rules");
                    mr = &rs[nrl++];
                    mr->lhs = s;
                    mr->rhs[0] = S;
                    mr->actln = actln;
                    mr->act = actcode;
                    mr->midpos = p - r->rhs;
                    if (mr->midpos > 0) {
                        mr->midrhs = yalloc(mr->midpos,
                                sizeof(Sym));
                        memcpy(mr->midrhs, r->rhs,
                                mr->midpos * sizeof(Sym));
                    }
                    *p++ = s;
                    if (p-r->rhs >= MaxRhs-1)
                        die("production rule too long");
                    goto rhsloop;
                } else {
                    /* End-of-rule action */
                    r->actln = actln;
                    r->act = actcode;
                }
            }
            *p = S;
        } while (tk==TBar);
        if (tk!=TSemi)
            die("syntax error, ; or | expected");
    }
}

/* -------------------------------------------------------------------------
 * Semantic-action translation and parser source emission
 * ------------------------------------------------------------------------- */
/* Translate Yacc-style $ references in an action into C expressions. */
void
actout(Rule *r)
{
    long l;
    int i, ar;
    char c, *p, *ty, tya[IdntSz];

    ar = slen(r->rhs);
    p = r->act;
    i = r->actln;
    if (!p)
        return;
    while ((c=*p++))
        switch (c) {
            case '\n':
                i++;
                /* fall through */
            default:
                fputc(c, fout);
                break;
            case '$':
                c = *p++;
                if (c == '$') {
                    fprintf(fout, "yyval");
                    if (doty) {
                        ty = is[r->lhs].type;
                        if (!ty[0]) {
                            lineno = i;
                            die("$$ has no type");
                        }
                        fprintf(fout, ".%s", ty);
                    }
                }
                else if (c == '<') {
                    ty = tya;
                    while (istok(*p) && ty-tya<IdntSz-1)
                        *ty++ = *p++;
                    *ty = 0;
                    if (*p++!='>') {
                        lineno = i;
                        die("unclosed tag field");
                    }
                    ty = tya;
                    c = *p++;
                    if (c == '$') {
                        fprintf(fout, "yyval.%s", ty);
                    } else {
                        if (!isdigit(c)) {
                            lineno = i;
                            die("number or $ expected afer tag field");
                        }
                        goto readnum;
                    }
                }
                else if (isdigit(c)) {
                    ty = 0;
readnum:
                    l = strtol(p-1, &p, 10);
                    if (r->midpos) {
                        /* mid-rule action: $N accesses
                         * enclosing rule's Nth symbol;
                         * valid range is 1..midpos */
                        if (l > r->midpos) {
                            lineno = i;
                            die("invalid $n in mid-rule action");
                        }
                        fprintf(fout, "ps[%d].val",
                                (int)l - r->midpos);
                    } else {
                        if (l > ar) {
                            lineno = i;
                            die("invalid $n");
                        }
                        fprintf(fout, "ps[%d].val", (int)l);
                    }
                    if (doty) {
                        if (!ty && l>0) {
                            if (r->midpos && r->midrhs)
                                ty = is[r->midrhs[l-1]].type;
                            else
                                ty = is[r->rhs[l-1]].type;
                        }
                        if (!ty || !ty[0]) {
                            lineno = i;
                            die("$n has no type");
                        }
                        fprintf(fout, ".%s", ty);
                    }
                }
                else {
                    fputc('$', fout);
                    fputc(c, fout);
                }
        }
    fputs("\n", fout);
}

/* Emit the parser skeleton, semantic-action cases and user epilogue. */
void
codeout()
{
    extern char *code0[], *code1[];
    char **p;
    Rule *r;
    int n, c;

    for (p=code0; *p; p++) {
        if (strcmp(*p, "\t\ttk = yytrns[YYLEX()];\n") == 0)
            fprintf(fout, "\t\ttk = yytrns[%s()];\n", lexfunc);
        else
            fputs(*p, fout);
    }
    for (n=0; n<nrl; n++) {
        fprintf(fout, "\tcase %d:\n", n);
        r = &rs[n];
        actout(r);
        fputs("\t\tbreak;\n", fout);
    }
    for (p=code1; *p; p++)
        fputs(*p, fout);
    while ((c=fgetc(fin))!=EOF)
        fputc(c, fout);
}

/* -------------------------------------------------------------------------
 * Command-line handling and program entry point
 * ------------------------------------------------------------------------- */
/* Parse command-line options and open all required input/output files. */
void
init(int ac, char *av[])
{
    int c, vf, df;
    char *pref, buf[100], *opt;

    (void) ac;
    pref = "y";
    vf = df = 0;
    for (av++; av[0] && av[0][0]=='-'; av++)
        for (opt = &av[0][1]; (c = *opt); opt++)
            switch (c) {
                case 'v':
                    vf = 1;
                    break;
                case 'd':
                    df = 1;
                    break;
                case 'b':
                    if ((pref = *++av))
                        break;
                    goto usage;
                default:
usage:
                    fputs("usage: myacc [-vd] [-b file_prefix] grammar\n", stderr);
                    exit(1);
            }

    if (!(srca = *av))
        goto usage;
    fin = fopen(srca, "r");
    fpro = tmpfile();
    if (strlen(pref) + 10 > sizeof buf)
        die("-b prefix too long");
    sprintf(buf, "%s.tab.c", pref);
    fout = fopen(buf, "w");
    if (vf) {
        sprintf(buf, "%s.output", pref);
        fgrm = fopen(buf, "w");
    }
    if (df) {
        sprintf(buf, "%s.tab.h", pref);
        fhdr = fopen(buf, "w");
        if (fhdr) {
            fprintf(fhdr, "#ifndef Y_TAB_H_\n");
            fprintf(fhdr, "#define Y_TAB_H_\n");
        }
    }
    if (!fin || !fout || !fpro || (!fgrm && vf) || (!fhdr && df))
        die("cannot open work files or temporary prologue");
}

/* Run the complete grammar-to-parser generation pipeline. */
int
main(int ac, char *av[])
{

    init(ac, av);
    getdecls();
    getgram();
    ginit();
    stgen();
    tblgen();
    stdump();
    actgen();
    tblout();
    codeout();

    if (srconf)
        fprintf(stderr, "%d shift/reduce conflicts\n", srconf);
    if (rrconf)
        fprintf(stderr, "%d reduce/reduce conflicts\n", rrconf);

    exit(0);
}

/* -------------------------------------------------------------------------
 * Generated parser runtime templates
 * -------------------------------------------------------------------------
 * The strings below are copied into the generated .tab.c file.  Keeping
 * this runtime in one place makes the parser skeleton easy to audit and
 * avoids requiring a separate runtime library.
 *//* Generated parser runtime, emitted as ordinary C. */

char *retcode = "\t\tyyval = ps[1].val; return 0;";

char *code0[] = {
    "\n",
    "YYSTYPE yylval;\n",
    "void yyerror(const char *);\n",
    "static void\n",
    "yyappend(char *buf, int cap, int *len, const char *text)\n",
    "{\n",
    "\twhile (*text && *len < cap - 1)\n",
    "\t\tbuf[(*len)++] = *text++;\n",
    "\tbuf[*len] = '\\0';\n",
    "}\n",
    "\n",
    "static void\n",
    "yysyntax_error(int s, int tk)\n",
    "{\n",
    "\tchar buf[256];\n",
    "\tint n, cnt, len;\n",
    "\n",
    "\tlen = 0;\n",
    "\tbuf[0] = '\\0';\n",
    "\tyyappend(buf, sizeof buf, &len, \"syntax error, unexpected \");\n",
    "\tyyappend(buf, sizeof buf, &len,\n",
    "\t\t(tk >= 0 && tk < yyntoks) ? yytokn[tk] : \"token\");\n",
    "\tcnt = 0;\n",
    "\tfor (n = 0; n < yyntoks && len < (int)sizeof buf - 20; n++) {\n",
    "\t\tint idx = yyadsp[s] + n;\n",
    "\t\tif (idx >= 0 && idx < (int)(sizeof yyact/sizeof yyact[0])\n",
    "\t\t    && yychk[idx] == n) {\n",
    "\t\t\tyyappend(buf, sizeof buf, &len,\n",
    "\t\t\t\tcnt == 0 ? \", expecting \" : \" or \");\n",
    "\t\t\tyyappend(buf, sizeof buf, &len, yytokn[n]);\n",
    "\t\t\tif (++cnt >= 5) {\n",
    "\t\t\t\tyyappend(buf, sizeof buf, &len, \" ...\");\n",
    "\t\t\t\tbreak;\n",
    "\t\t\t}\n",
    "\t\t}\n",
    "\t}\n",
    "\tyyerror(buf);\n",
    "}\n",
    "\n",
    "int\n",
    "yyparse(void)\n",
    "{\n",
    "	enum {\n",
    "		StackSize = 1000,\n",
    "		ActSz = sizeof yyact / sizeof yyact[0],\n",
    "	};\n",
    "	struct {\n",
    "		YYSTYPE val;\n",
    "		int state;\n",
    "	} stk[StackSize], *ps;\n",
    "	int r, h, n, s, tk;\n",
    "	YYSTYPE yyval;\n",
    "	struct {\n",
    "		YYSTYPE val;\n",
    "		int state;\n",
    "	} slax_stk[StackSize];\n",
    "\tint slax_ps_off, slax_s;\n",
    "	int slax_pending = 0;\n",
    "	int slax_idxi = 0; /* index into yyidtoks[] to try next */\n",
    "\n",
    "	ps = stk;\n",
    "	ps->state = s = yyini;\n",
    "	tk = -1;\n",
    "/* Main parse loop: fetch a lookahead token and consult ACTION. */\n",
    "loop:\n",
    "	n = yyadsp[s];\n",
    "	if (tk < 0 && n > -yyntoks)\n",
    "		tk = yytrns[YYLEX()];\n",
    "	n += tk;\n",
    "	if (n < 0 || n >= ActSz || yychk[n] != tk) {\n",
    "		/* When a keyword has no action in the current state, check if\n",
    "		 * any identifier token would have a valid shift. If so, save\n",
    "		 * full parser state. If default reductions eventually lead\n",
    "		 * to an error, backtrack and retry as identifier. */\n",
    "		if (tk >= 0 && yykw[tk] && !slax_pending) {\n",
    "			int _ii;\n",
    "			for (_ii = 0; _ii < yyidtokn; _ii++) {\n",
    "				int _idt = yyidtoks[_ii];\n",
    "				int _idn = yyadsp[s] + _idt;\n",
    "				if (_idn >= 0 && _idn < ActSz && yychk[_idn] == _idt) {\n",
    "					slax_ps_off = ps - stk;\n",
    "					slax_s = s;\n",
    "					slax_idxi = _ii;\n",
    "\t\t\t\t\t{ int _copy; for (_copy = 0; _copy <= slax_ps_off; _copy++) { slax_stk[_copy].val = stk[_copy].val; slax_stk[_copy].state = stk[_copy].state; } }\n",
    "					slax_pending = 1;\n",
    "					break;\n",
    "				}\n",
    "			}\n",
    "		}\n",
    "		r = yyadef[s];\n",
    "		if (r < 0) {\n",
    "			if (slax_pending) {\n",
    "\t\t\t\t{ int _copy; for (_copy = 0; _copy <= slax_ps_off; _copy++) { stk[_copy].val = slax_stk[_copy].val; stk[_copy].state = slax_stk[_copy].state; } }\n",
    "				ps = stk + slax_ps_off;\n",
    "				s = slax_s;\n",
    "				tk = yyidtoks[slax_idxi];\n",
    "				/* check if more id tokens to try on next failure */\n",
    "				{\n",
    "					int _ni;\n",
    "					slax_pending = 0;\n",
    "					for (_ni = slax_idxi+1; _ni < yyidtokn; _ni++) {\n",
    "						int _idt = yyidtoks[_ni];\n",
    "						int _idn = yyadsp[s] + _idt;\n",
    "						if (_idn >= 0 && _idn < ActSz && yychk[_idn] == _idt) {\n",
    "							slax_idxi = _ni;\n",
    "							slax_pending = 1;\n",
    "							break;\n",
    "						}\n",
    "					}\n",
    "				}\n",
    "				goto loop;\n",
    "			}\n",
    "			yysyntax_error(s, tk);\n",
    "			return -1;\n",
    "		}\n",
    "		goto reduce;\n",
    "	}\n",
    "	n = yyact[n];\n",
    "	if (n == -1) {\n",
    "		yysyntax_error(s, tk);\n",
    "		return -1;\n",
    "	}\n",
    "	if (n < 0) {\n",
    "		r = - (n+2);\n",
    "		goto reduce;\n",
    "	}\n",
    "	tk = -1;\n",
    "	yyval = yylval;\n",
    "	slax_pending = 0;\n",
    "/* Shift/push: save the semantic value and enter the target state. */\n",
    "stack:\n",
    "	ps++;\n",
    "	if (ps-stk >= StackSize) {\n",
    "		yyerror(\"parser stack overflow\");\n",
    "		return -2;\n",
    "	}\n",
    "	s = n;\n",
    "	ps->state = s;\n",
    "	ps->val = yyval;\n",
    "	goto loop;\n",
    "/* Reduction: pop the RHS, run its action, then consult GOTO. */\n",
    "reduce:\n",
    "	ps -= yyr1[r];\n",
    "	h = yyr2[r];\n",
    "	s = ps->state;\n",
    "	n = yygdsp[h] + s;\n",
    "	if (n < 0 || n >= ActSz || yychk[n] != yyntoks+h)\n",
    "		n = yygdef[h];\n",
    "	else\n",
    "		n = yyact[n];\n",
    "	switch (r) {\n",
    0
};

char *code1[] = {
    "	}\n",
    "	goto stack;\n",
    "}\n",
    0
};
