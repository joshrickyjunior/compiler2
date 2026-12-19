/*
 * miniyacc_professional.c
 * -----------------------
 * A compact, self-contained LALR(1) parser generator written in C11.
 *
 * This implementation keeps the original miniyacc grammar dialect while
 * strengthening input validation, memory safety, diagnostics, and generated
 * parser readability.  It intentionally emits normal C declarations and
 * statements rather than depending on a macro-heavy parser runtime.
 *
 * Responsibilities
 * -----------------
 * The program reads a yacc-like grammar and performs five major tasks:
 *
 *   1. Parse token declarations, precedence declarations and productions.
 *   2. Compute nullable and FIRST sets for the grammar symbols.
 *   3. Construct the canonical LR(0) item graph and propagate lookaheads
 *      to obtain LALR(1) states.
 *   4. Build and compress the ACTION and GOTO tables.
 *   5. Emit a C parser, including its tables and semantic-action switch.
 *
 * Grammar features supported by this implementation include %token, %type,
 * %left, %right, %nonassoc, %start, %prec, %union, %keyword, %identifier,
 * %lexical, %{ ... %}, alternatives, C action blocks and Yacc-style $ values.
 *
 * The generated parser uses ordinary C declarations and statements. Named
 * tokens are emitted as enum constants, YYSTYPE is a typedef, and the lexer
 * is called directly. The optional header has a conventional include guard;
 * otherwise the generator adds no preprocessor directives to generated code.
 * The generator itself is written in portable C11.
 *
 * Resource limits are kept explicit in the constants below.  Exceeding a
 * limit is reported as a grammar error rather than causing an unchecked write.
 *
 * See LICENSE for copyright and license details.
 */
/* -------------------------------------------------------------------------
 * Standard library dependencies
 * ------------------------------------------------------------------------- */
#include <assert.h>
#include <ctype.h>
#include <stdio.h>
#include <stdarg.h>
#include <errno.h>
#include <stdint.h>
#include <limits.h>
#include <stdlib.h>
#include <string.h>

/* -------------------------------------------------------------------------
 * Core types and symbol numbering
 * ------------------------------------------------------------------------- */
typedef int SymbolId;
typedef struct Production Production;
typedef struct TerminalSet TerminalSet;
typedef struct SymbolInfo SymbolInfo;
typedef struct LRItem LRItem;
typedef struct LRState LRState;
typedef struct ParseTableRow ParseTableRow;

/*
 * Symbols are integer IDs. Terminals occupy [0, terminal_count), while
 * non-terminals start at MAX_TERMINALS. SYMBOL_END terminates each RHS.
 *
 * ACTION entries use positive values for shifts, zero for an empty slot,
 * and negative values for reductions.  map_reduce_action() encodes/decodes a
 * rule index while reserving -1 for the explicit nonassociative-error action.
 */
static const SymbolId SYMBOL_END = -1;

/* The reduction encoding is deliberately involutive:
 * map_reduce_action(rule) produces an ACTION value, and applying it again
 * recovers the original rule number.  This also keeps -1 reserved for the
 * explicit non-associative error action.
 */
static int
map_reduce_action(int value)
{
    return -(value + 2);
}

/* Terminal lookahead sets are compact bit vectors indexed by token ID. */
static int
terminal_set_contains(const unsigned *words, int terminal)
{
    return (words[terminal / 32] & (1U << (terminal % 32))) != 0;
}

static void
terminal_set_insert(unsigned *words, int terminal)
{
    words[terminal / 32] |= (1U << (terminal % 32));
}

enum {
    IDENTIFIER_CAPACITY = 64,
    MAX_RHS_LENGTH = 32,
    MAX_TERMINALS = 1000,
    MAX_NONTERMINALS = 1000,
    MAX_PRODUCTIONS = 5000,
    MAX_ITEMS_PER_STATE = 1000,

    TERMINAL_SET_WORDS = (MAX_TERMINALS + 31) / 32,
    FIRST_NONTERMINAL = MAX_TERMINALS
};

/* One production: a non-terminal on the left and a symbol sequence on the right. */
struct Production {
    SymbolId left_hand_side;              /* The production's left-hand non-terminal. */
    SymbolId right_hand_side[MAX_RHS_LENGTH]; /* RHS, terminated by SYMBOL_END. */
    const char *semantic_action;          /* User action, or NULL when absent. */
    int action_line;                      /* Source line on which the action begins. */
    int precedence;                       /* Effective production precedence. */
    int midrule_position;                 /* RHS length before a mid-rule action. */
    SymbolId *midrule_rhs;                /* Prefix used to resolve mid-rule $n types. */
};

/* Bit set of terminal IDs; used for FIRST and LR lookahead sets. */
struct TerminalSet {
    unsigned word_bits[TERMINAL_SET_WORDS];
};

/* Precedence handling policy attached to grammar terminals. */
typedef enum {
    ASSOC_NONE,
    ASSOC_LEFT,
    ASSOC_RIGHT,
    ASSOC_NONASSOC
} Associativity;

/* Metadata associated with a terminal or non-terminal symbol. */
struct SymbolInfo {
    int nullable;              /* Non-zero when the non-terminal can derive epsilon. */
    TerminalSet first_set;     /* FIRST set (only meaningful for non-terminals). */
    int precedence;            /* Precedence level; zero means unspecified. */
    Associativity associativity; /* Associativity declared for a terminal. */
    char name[IDENTIFIER_CAPACITY];
    char type[IDENTIFIER_CAPACITY]; /* YYSTYPE union member selected for this symbol. */
    int is_keyword;              /* Non-zero when this terminal is a keyword. */
};

/* LR item: a production, a dot position in its RHS, and its lookahead set. */
struct LRItem {
    Production *production;
    int dot_position;
    TerminalSet lookaheads;
};

/* A parser state, represented as a sorted set of LR items. */
struct LRState {
    int state_number;                         /* Assigned when parse tables are built. */
    int item_count;                           /* Number of entries in items[]. */
    LRItem items[MAX_ITEMS_PER_STATE];
    LRState **transitions;                    /* Indexed by terminal/non-terminal ID. */
    int lookaheads_changed;                   /* Closure/transitions need revisiting. */
};

/* One uncompressed ACTION or GOTO row and its selected default value. */
struct ParseTableRow {
    int default_value;         /* Most frequent entry, or -1 when no default exists. */
    int omitted_entry_count;   /* Number of entries removed into the default value. */
    int *entries;               /* Dense ACTION or GOTO row. */
};

/* -------------------------------------------------------------------------
 * Generator state
 * ------------------------------------------------------------------------- */
/* Diagnostic formats used when a grammar contains parser conflicts. */
static const char shift_reduce_conflict_format[] = "shift/reduce conflict state %d token %s\n";
static const char reduce_reduce_conflict_format[] = "reduce/reduce conflict state %d token %s\n";

/* Scratch state reused while computing GOTO transitions. */
static LRState transition_scratch_state;

/* Symbol, production, state and terminal counts. */
static int production_count, symbol_count, state_count, terminal_count;
static Production productions[MAX_PRODUCTIONS];
static SymbolInfo symbol_info[MAX_TERMINALS + MAX_NONTERMINALS];
static LRState **states;                 /* LALR states, ordered by LR kernel. */
static ParseTableRow *action_rows;       /* ACTION table: [state][terminal]. */
static ParseTableRow *goto_rows;         /* GOTO table: [non-terminal][state]. */
static SymbolId start_symbol;            /* %start symbol, or the first production's LHS. */
static LRState *initial_state;           /* Initial state of the augmented grammar. */
static int has_union_type;               /* Whether %union type checking is enabled. */

static int shift_reduce_conflicts;
static int reduce_reduce_conflicts;
static int packed_table_size;            /* Used slots in the displacement-compressed table. */
static size_t packed_table_capacity;     /* Allocated capacity of packed_action_values/checks. */
static SymbolId identifier_tokens[MAX_RHS_LENGTH]; /* Tokens eligible for identifier fallback. */
static int identifier_token_count = 0;
static char lexer_function_name[IDENTIFIER_CAPACITY] = "yylex"; /* Lexer function named by %lexical. */
/* Displacement-compressed ACTION/GOTO tables. */
static int *packed_action_values; /* Packed ACTION and GOTO values. */
static int *packed_check_values;  /* Key at each slot; rejects false matches. */
static int *action_displacements; /* One displacement per parser state. */
static int *goto_displacements;   /* One displacement per non-terminal. */

static int source_line = 1;
static const char *grammar_filename;
static FILE *grammar_input;         /* Input grammar source. */
static FILE *parser_output;         /* Generated C parser. */
static FILE *report_output;         /* Optional LR state/conflict report. */
static FILE *header_output_stream;  /* Optional token and parser declarations. */
static FILE *prologue_temp_file;    /* Deferred %{ ... %} prologue. */
static char *union_definition;      /* Text of the %union body. */
static const char *accept_action;
static const char *runtime_prefix_lines[256];
static const char *runtime_suffix_lines[32];
static const char *program_name = "miniyacc";
static const char *output_prefix = "y";
static int verbose_output;
static int header_output;
static void close_open_streams(void);

/* -------------------------------------------------------------------------
 * Allocation, diagnostics and small utility functions
 * ------------------------------------------------------------------------- */
/* Report a contextual error and terminate the generator. */
static void
fatal_error(const char *format, ...)
{
    va_list arguments;

    if (grammar_filename != NULL)
        fprintf(stderr, "%s:%d: error: ", grammar_filename, source_line);
    else
        fprintf(stderr, "miniyacc: error: ");

    va_start(arguments, format);
    vfprintf(stderr, format, arguments);
    va_end(arguments);
    fputc('\n', stderr);
    close_open_streams();
    exit(EXIT_FAILURE);
}

/* Check count * element_size before any allocation. */
static size_t
checked_array_size(size_t count, size_t element_size)
{
    if (element_size != 0 && count > SIZE_MAX / element_size)
        fatal_error("requested allocation is too large");
    return count * element_size;
}

/* Allocate zero-initialized storage, checking multiplication overflow. */
static void *
allocate_zeroed(size_t count, size_t element_size)
{
    void *memory;

    if (count == 0)
        count = 1;
    if (element_size == 0)
        fatal_error("invalid zero-sized allocation request");

    (void)checked_array_size(count, element_size);
    memory = calloc(count, element_size);
    if (memory == NULL)
        fatal_error("out of memory");
    return memory;
}

/* Resize an array without losing its original pointer on allocation error. */
static void *
resize_array(void *old_memory, size_t count, size_t element_size)
{
    void *new_memory;
    size_t bytes = checked_array_size(count, element_size);

    if (bytes == 0)
        bytes = element_size;
    new_memory = realloc(old_memory, bytes);
    if (new_memory == NULL)
        fatal_error("out of memory");
    return new_memory;
}

/* Sort productions by LHS; productions with the same LHS stay adjacent. */
static int
compare_productions_by_lhs(const void *a, const void *b)
{
    return ((Production *)a)->left_hand_side - ((Production *)b)->left_hand_side;
}

/* Find the first production whose left-hand side is the requested symbol. */
static Production *
find_first_production(SymbolId left_hand_symbol)
{
    Production *r;
    Production k;

    k.left_hand_side = left_hand_symbol;
    r = bsearch(&k, productions, (size_t)production_count, sizeof *r, compare_productions_by_lhs);
    if (r != 0)
        while (r > productions && r[-1].left_hand_side == left_hand_symbol)
            r--;
    return r;
}

/* Return the length of an RHS, stopping at its SYMBOL_END sentinel. */
static int
rhs_length(SymbolId *l)
{
    int n;

    for (n=0; *l!=SYMBOL_END; n++, l++);
    return n;
}

/* Clear a terminal bit set. */
static void
clear_terminal_set(TerminalSet *ts)
{
    memset(ts, 0, sizeof *ts);
}

/* Union tsb into tsa; return non-zero only if tsa changed. */
static int
merge_terminal_sets(TerminalSet *tsa, TerminalSet *tsb)
{
    int n;
    unsigned *a, *b, c, t;

    c = 0;
    a = tsa->word_bits;
    b = tsb->word_bits;
    n = (31+terminal_count)/32;
    while (n-- > 0) {
        t = *a;
        *a |= *b++;
        c |= t ^ *a++;
    }
    return !!c;
}

/* Add FIRST(sequence) to ts; last supplies lookaheads after epsilon. */
static void
add_first_of_sequence(TerminalSet *ts, SymbolId *stnc, TerminalSet *last)
{
    SymbolId f;

    f = stnc[0];
    if (f == SYMBOL_END) {
        if (last)
            merge_terminal_sets(ts, last);
        return;
    }
    if (f < terminal_count) {
        terminal_set_insert(ts->word_bits, f);
        return;
    }
    if (symbol_info[f].nullable)
        add_first_of_sequence(ts, stnc+1, last);
    merge_terminal_sets(ts, &symbol_info[f].first_set);
}

/* Compute nullable and FIRST information to a fixed point. */
static void
compute_grammar_sets(void)
{
    int chg;
    Production *r;
    SymbolInfo *i;
    SymbolId *s;
    TerminalSet ts;

    /* FIRST and nullable sets depend on one another.  Revisit every rule
     * until a complete pass adds no new information. */
    do {
        chg = 0;
        for (r=productions; r-productions<production_count; r++) {
            i = &symbol_info[r->left_hand_side];
            for (s=r->right_hand_side; *s!=SYMBOL_END; s++)
                if (!symbol_info[*s].nullable)
                    goto nonul;
            chg |= i->nullable == 0;
            i->nullable = 1;
nonul:
            clear_terminal_set(&ts);
            add_first_of_sequence(&ts, r->right_hand_side, 0);
            chg |= merge_terminal_sets(&i->first_set, &ts);
        }
    } while (chg);
}

/* -------------------------------------------------------------------------
 * LALR(1) item-set construction
 * ------------------------------------------------------------------------- */
/* Compare two LR items by production, then by dot position. */
static int
compare_lr_items(LRItem *a, LRItem *b)
{
    if (a->production != b->production)
        return (a->production > b->production) - (a->production < b->production);
    return a->dot_position - b->dot_position;
}

/* qsort adapter for LR item comparison. */
static int
compare_lr_items_for_sort(const void *a, const void *b)
{
    return compare_lr_items((LRItem *)a, (LRItem *)b);
}

/* Locate an LR item by production and dot position. */
static LRItem *
find_item(LRState *state, Production *rule, int dot)
{
    int n;

    for (n = 0; n < state->item_count; n++) {
        LRItem *item = &state->items[n];
        if (item->production == rule && item->dot_position == dot)
            return item;
    }
    return NULL;
}

/*
 * Compute the closure of an LR state.
 *
 * For every item A -> alpha . B beta, add B -> . gamma for each
 * production of B.  The lookahead set is FIRST(beta, lookahead(A)).
 * Repeating the pass until no set changes computes the fixed point.
 * Kernel items remain at the beginning of items[]; closure items are appended.
 */
static void
close_lr_state(LRState *state)
{
    int changed;
    int n;

    do {
        changed = 0;

        /* item_count may grow during this loop; newly added items are visited too. */
        for (n = 0; n < state->item_count; n++) {
            LRItem *item = &state->items[n];
            SymbolId symbol = item->production->right_hand_side[item->dot_position];
            Production *rule;
            TerminalSet lookahead;

            if (symbol == SYMBOL_END || symbol < FIRST_NONTERMINAL)
                continue;

            rule = find_first_production(symbol);
            if (rule == NULL)
                fatal_error("non-terminal has no production rules");

            clear_terminal_set(&lookahead);
            add_first_of_sequence(&lookahead, &item->production->right_hand_side[item->dot_position + 1], &item->lookaheads);

            for (; rule - productions < production_count && rule->left_hand_side == symbol; rule++) {
                LRItem *existing = find_item(state, rule, 0);

                if (existing != NULL) {
                    changed |= merge_terminal_sets(&existing->lookaheads, &lookahead);
                    continue;
                }

                if (state->item_count >= MAX_ITEMS_PER_STATE)
                    fatal_error("too many LR items in one state");

                existing = &state->items[state->item_count++];
                existing->production = rule;
                existing->dot_position = 0;
                existing->lookaheads = lookahead;
                changed = 1;
            }
        }
    } while (changed);
}

/* Compute the kernel reached from a state after consuming one symbol. */
static void
build_goto_kernel(LRState *state, SymbolId symbol)
{
    LRItem *t, *t1;
    int n;

    transition_scratch_state.item_count = 0;
    for (n = 0, t = state->items; n < state->item_count; n++, t++) {
        if (t->production->right_hand_side[t->dot_position] != symbol)
            continue;
        t1 = &transition_scratch_state.items[transition_scratch_state.item_count++];
        *t1 = *t;
        t1->dot_position++;
    }
    qsort(transition_scratch_state.items, (size_t)transition_scratch_state.item_count, sizeof transition_scratch_state.items[0], compare_lr_items_for_sort);
}

/* Order item sets; kernel items determine state identity. */
static int
compare_state_kernels(LRState *a, LRState *b)
{
    LRItem *ta, *tb, *ma, *mb;
    int c;

    ta = a->items;
    tb = b->items;
    ma = ta+a->item_count;
    mb = tb+b->item_count;
    for (;;) {
        if (ta==ma || ta->dot_position==0)
            return -(tb<mb && tb->dot_position);
        if (tb==mb || tb->dot_position==0)
            return +(ta<ma && ta->dot_position);
        if ((c=compare_lr_items(ta++, tb++)))
            return c;
    }
}

/* Intern a state, merging lookaheads when an equivalent state exists. */
static int
intern_state(LRState **pi)
{
    LRState *i, *i1;
    int lo, hi, mid, n, chg;

    /* Locate the insertion point while keeping states ordered by LR kernel. */
    i = *pi;
    lo = 0;
    hi = state_count - 1;
    if (hi<0 || compare_state_kernels(i, states[hi])>0)
        hi++;
    else if (compare_state_kernels(i, states[lo])<=0)
        hi = lo;
    else
        while (hi-lo!=1) {
            mid = (lo+hi)/2;
            if (compare_state_kernels(states[mid], i)<0)
                lo = mid;
            else
                hi = mid;
        }
    if (hi<state_count && compare_state_kernels(states[hi], i)==0) {
        chg = 0;
        i1 = states[hi];
        for (n=0; n<i->item_count; n++)
            chg |= merge_terminal_sets(&i1->items[n].lookaheads, &i->items[n].lookaheads);
        i1->lookaheads_changed |= chg;
        *pi = i1;
        return chg;
    } else {
        if (state_count == INT_MAX)
            fatal_error("too many parser states");
        state_count++;
        states = resize_array(states, (size_t)state_count, sizeof states[0]);
        memmove(&states[hi+1], &states[hi], (size_t)(state_count - 1 - hi) * sizeof states[0]);
        i->transitions = allocate_zeroed((size_t)symbol_count, sizeof i->transitions[0]);
        i->lookaheads_changed = 1;
        i1 = allocate_zeroed(1, sizeof *i1);
        *i1 = *i;
        *pi = states[hi] = i1;
        return 1;
    }
}

/* Enumerate the reachable LALR states and their symbol transitions. */
static void
build_lalr_states(void)
{
    SymbolId s;
    Production *r;
    LRState *i, *i1;
    LRItem tini;
    int n, chg;

    initial_state = &transition_scratch_state;
    r = find_first_production(FIRST_NONTERMINAL);
    tini.production = r;
    tini.dot_position = 0;
    clear_terminal_set(&tini.lookaheads);
    terminal_set_insert(tini.lookaheads.word_bits, 0);
    transition_scratch_state.item_count = 0;
    transition_scratch_state.items[transition_scratch_state.item_count++] = tini;
    intern_state(&initial_state);
    do {
        chg = 0;
        for (n=0; n<state_count; n++) {
            i = states[n];
            if (!i->lookaheads_changed)
                continue;
            i->lookaheads_changed = 0;
            close_lr_state(i);
            for (s=0; s<symbol_count; s++) {
                build_goto_kernel(i, s);
                i1 = &transition_scratch_state;
                if (!i1->item_count) {
                    i->transitions[s] = 0;
                    continue;
                }
                chg |= intern_state(&i1);
                i->transitions[s] = i1;
            }
        }
    } while (chg);
}

/* -------------------------------------------------------------------------
 * ACTION/GOTO table construction
 * ------------------------------------------------------------------------- */
/* Resolve shift/reduce conflicts using precedence and associativity. */
static Associativity
resolve_precedence(Production *r, SymbolId s, int state_number)
{
    if (!r->precedence || !symbol_info[s].precedence) {
conflict:
        if (report_output)
            fprintf(report_output, shift_reduce_conflict_format, state_number, symbol_info[s].name);
        shift_reduce_conflicts++;
        return ASSOC_RIGHT;
    }
    if (r->precedence==symbol_info[s].precedence) {
        if (symbol_info[s].associativity == ASSOC_NONE)
            goto conflict;
        return symbol_info[s].associativity;
    } else
        if (r->precedence<symbol_info[s].precedence)
            return ASSOC_RIGHT;
        else
            return ASSOC_LEFT;
}

/* Add the shift or reduction implied by one item to an ACTION row. */
static void
add_item_action(int *tbl, LRState *i, LRItem *t)
{
    Associativity action;
    SymbolId s;

    s = t->production->right_hand_side[t->dot_position];
    if (s!=SYMBOL_END) {
        /* shift */
        if (s>=terminal_count || tbl[s]==-1)
            return;
        assert(i->transitions[s]);
        action = ASSOC_RIGHT;
        if (tbl[s] && tbl[s] != i->transitions[s]->state_number) {
            assert(tbl[s]<=0);
            action = resolve_precedence(&productions[map_reduce_action(tbl[s])], s, i->state_number-1);
        }
        switch (action) {
            case ASSOC_RIGHT:
                tbl[s] = i->transitions[s]->state_number;
                break;
            case ASSOC_NONASSOC:
                tbl[s] = -1;
                break;
            default:
                break; /* Keep the existing action. */
        }
    } else
        /* reduce */
        for (s=0; s<terminal_count; s++) {
            if (!terminal_set_contains(t->lookaheads.word_bits, s))
                continue;
            /* default to shift if conflict occurs */
            if (!tbl[s])
                action = ASSOC_LEFT;
            else if (tbl[s]<0) {
                if (report_output)
                    fprintf(report_output, reduce_reduce_conflict_format, i->state_number-1, symbol_info[s].name);
                reduce_reduce_conflicts++;
                action = ASSOC_RIGHT;
            } else
                action = resolve_precedence(t->production, s, i->state_number-1);
            switch (action) {
                case ASSOC_LEFT:
                    tbl[s] = map_reduce_action((int)(t->production - productions));
                    break;
                case ASSOC_NONASSOC:
                    tbl[s] = -1;
                    break;
                default:
                    break; /* Keep the existing shift action. */
            }
        }
}

/*
 * Select a repeated default entry and remove it from the dense row.
 * For ACTION rows, shift actions and explicit error entries are not eligible;
 * for GOTO rows, every non-zero transition may become the default.
 */
static void
choose_default_entry(ParseTableRow *row, int entry_count, int excluded_threshold)
{
    int position;
    int candidate_position;
    int candidate_value;
    int occurrence_count;
    int default_value;
    int most_frequent_count;

    default_value = -1;
    most_frequent_count = 0;
    row->omitted_entry_count = 0;

    for (position = 0; position < entry_count; position++) {
        candidate_value = row->entries[position];
        if (candidate_value == 0)
            row->omitted_entry_count++;
        if (candidate_value >= excluded_threshold || candidate_value == 0)
            continue;

        occurrence_count = 1;
        for (candidate_position = position + 1;
             candidate_position < entry_count; candidate_position++) {
            if (row->entries[candidate_position] == candidate_value)
                occurrence_count++;
        }

        if (occurrence_count > most_frequent_count) {
            default_value = candidate_value;
            most_frequent_count = occurrence_count;
        }
    }

    row->default_value = default_value;
    if (most_frequent_count != 0) {
        for (position = 0; position < entry_count; position++) {
            if (row->entries[position] == default_value) {
                row->entries[position] = 0;
                row->omitted_entry_count++;
            }
        }
    }
}

/* Convert state transitions and completed items into dense table rows. */
static void
build_parse_tables(void)
{
    ParseTableRow *r;
    LRState *i;
    int n, m;

    for (n=0; n<state_count; n++)
        states[n]->state_number = n+1;
    action_rows = allocate_zeroed((size_t)state_count, sizeof action_rows[0]);
    goto_rows = allocate_zeroed((size_t)(symbol_count-MAX_TERMINALS), sizeof goto_rows[0]);
    /* fill action table */
    for (n=0; n<state_count; n++) {
        r = &action_rows[n];
        r->entries = allocate_zeroed((size_t)terminal_count, sizeof r->entries[0]);
        for (i=states[n], m=0; m<i->item_count; m++)
            add_item_action(r->entries, i, &i->items[m]);
        choose_default_entry(r, terminal_count, -1);
        r->default_value = map_reduce_action(r->default_value); /* map_reduce_action(-1) == -1 */
    }
    /* fill goto table */
    for (n=MAX_TERMINALS; n<symbol_count; n++) {
        r = &goto_rows[n-MAX_TERMINALS];
        r->entries = allocate_zeroed((size_t)state_count, sizeof r->entries[0]);
        for (m=0; m<state_count; m++)
            if (states[m]->transitions[n])
                r->entries[m] = states[m]->transitions[n]->state_number;
        choose_default_entry(r, state_count, state_count+1);
    }
}

/* Place the densest rows first during displacement packing. */
static int
compare_rows_by_density(const void *a, const void *b)
{
    return (*(ParseTableRow **)a)->omitted_entry_count - (*(ParseTableRow **)b)->omitted_entry_count;
}

/* Ensure a non-negative packed-table slot is allocated and initialized. */
static void
ensure_packed_slot(size_t index)
{
    size_t old_capacity;
    size_t new_capacity;
    size_t slot;

    if (index < packed_table_capacity)
        return;

    old_capacity = packed_table_capacity;
    new_capacity = (old_capacity == 0) ? 64 : old_capacity;
    while (new_capacity <= index) {
        if (new_capacity > (size_t)INT_MAX / 2)
            fatal_error("packed parse table exceeds supported integer range");
        new_capacity *= 2;
    }

    packed_action_values = resize_array(packed_action_values, new_capacity, sizeof packed_action_values[0]);
    packed_check_values = resize_array(packed_check_values, new_capacity, sizeof packed_check_values[0]);
    for (slot = old_capacity; slot < new_capacity; slot++) {
        packed_action_values[slot] = 0;
        packed_check_values[slot] = -1;
    }
    packed_table_capacity = new_capacity;
}

/* Convert a displacement and a row column into a checked table index. */
static int
packed_index(int displacement, int column)
{
    long long index = (long long)displacement + (long long)column;

    if (index < INT_MIN || index > INT_MAX)
        fatal_error("parse table displacement overflow");
    if (index >= 0)
        ensure_packed_slot((size_t)index);
    return (int)index;
}

/* Pack ACTION and GOTO rows into shared arrays with displacement checks. */
static void
pack_parse_tables(void)
{
    ParseTableRow **ordered_rows;
    ParseTableRow *row;
    size_t row_count;
    size_t column;
    int n;
    int m;
    int displacement;
    int nonterminal_count;

    packed_table_size = 0;
    row_count = (size_t)state_count + (size_t)(symbol_count - MAX_TERMINALS);
    ordered_rows = allocate_zeroed(row_count, sizeof ordered_rows[0]);

    packed_table_capacity = checked_array_size((size_t)state_count, (size_t)symbol_count);
    if (packed_table_capacity == 0)
        packed_table_capacity = 1;
    packed_action_values = allocate_zeroed(packed_table_capacity, sizeof packed_action_values[0]);
    packed_check_values = allocate_zeroed(packed_table_capacity, sizeof packed_check_values[0]);
    for (column = 0; column < packed_table_capacity; column++)
        packed_check_values[column] = -1;

    action_displacements = allocate_zeroed((size_t)state_count, sizeof action_displacements[0]);

    /* ACTION: put the most populated rows into the shared table first. */
    for (n = 0; n < state_count; n++)
        ordered_rows[n] = &action_rows[n];
    qsort(ordered_rows, (size_t)state_count, sizeof ordered_rows[0], compare_rows_by_density);

    for (n = 0; n < state_count; n++) {
        row = ordered_rows[n];
        displacement = 0;
        for (m = 0; m < terminal_count && row->entries[m] == 0; m++)
            displacement--;

        for (;;) {
            int conflict = 0;

            for (m = 0; m < terminal_count; m++) {
                int index = packed_index(displacement, m);
                if (index < 0)
                    continue;
                if (packed_check_values[index] >= 0 &&
                    ((row->entries[m] != 0 &&
                      (packed_check_values[index] != m || packed_action_values[index] != row->entries[m])) ||
                     (row->entries[m] == 0 && packed_check_values[index] == m))) {
                    conflict = 1;
                    break;
                }
            }
            if (!conflict)
                break;
            if (displacement == INT_MAX)
                fatal_error("unable to pack ACTION table");
            displacement++;
        }

        action_displacements[row - action_rows] = displacement;
        for (m = 0; m < terminal_count; m++) {
            int index;
            if (row->entries[m] == 0)
                continue;
            index = packed_index(displacement, m);
            if (index < 0)
                fatal_error("internal error: negative ACTION table index");
            packed_check_values[index] = m;
            packed_action_values[index] = row->entries[m];
            if (index >= packed_table_size)
                packed_table_size = index + 1;
        }
    }

    /* GOTO: use separate check keys, so ACTION and GOTO can share storage. */
    nonterminal_count = symbol_count - MAX_TERMINALS;
    goto_displacements = allocate_zeroed((size_t)nonterminal_count, sizeof goto_displacements[0]);
    for (n = 0; n < nonterminal_count; n++)
        ordered_rows[n] = &goto_rows[n];
    qsort(ordered_rows, (size_t)nonterminal_count,
          sizeof ordered_rows[0], compare_rows_by_density);

    for (n = 0; n < nonterminal_count; n++) {
        int first_nonzero = 0;

        row = ordered_rows[n];
        displacement = 0;
        while (first_nonzero < state_count && row->entries[first_nonzero] == 0) {
            displacement--;
            first_nonzero++;
        }

        for (;;) {
            int conflict = 0;

            for (m = first_nonzero; m < state_count; m++) {
                int index = packed_index(displacement, m);
                if (row->entries[m] != 0 && packed_check_values[index] >= 0) {
                    conflict = 1;
                    break;
                }
            }
            if (!conflict)
                break;
            if (displacement == INT_MAX)
                fatal_error("unable to pack GOTO table");
            displacement++;
        }

        goto_displacements[row - goto_rows] = displacement;
        for (m = first_nonzero; m < state_count; m++) {
            int index;
            if (row->entries[m] == 0)
                continue;
            index = packed_index(displacement, m);
            if (index < 0)
                fatal_error("internal error: negative GOTO table index");
            packed_check_values[index] = terminal_count + (int)(row - goto_rows);
            packed_action_values[index] = row->entries[m];
            if (index >= packed_table_size)
                packed_table_size = index + 1;
        }
    }

    free(ordered_rows);
}

/* -------------------------------------------------------------------------
 * C source and parser-table emission
 * ------------------------------------------------------------------------- */
/* Emit one integer table as a read-only C integer array. */
static void
emit_integer_array(char *name, int *t, int n)
{
    int i;

    fprintf(parser_output, "static const int %s[] = {", name);
    for (i=0; i<n; i++) {
        if (i % 10 == 0)
            fprintf(parser_output, "\n");
        fprintf(parser_output, "%4d", t[i]);
        if (i != n-1)
            fprintf(parser_output, ",");
    }
    fprintf(parser_output, "\n};\n");
}

/* Return non-zero only for a valid, non-keyword C identifier. */
static int
is_c_identifier(const char *name)
{
    static const char * const keywords[] = {
        "auto", "break", "case", "char", "const", "continue", "default",
        "do", "double", "else", "enum", "extern", "float", "for", "goto",
        "if", "inline", "int", "long", "register", "restrict", "return",
        "short", "signed", "sizeof", "static", "struct", "switch", "typedef",
        "union", "unsigned", "void", "volatile", "while", "_Alignas",
        "_Alignof", "_Atomic", "_Bool", "_Complex", "_Generic", "_Imaginary",
        "_Noreturn", "_Static_assert", "_Thread_local", NULL
    };
    const unsigned char *p = (const unsigned char *)name;
    size_t index;

    if (!((*p >= 'A' && *p <= 'Z') || (*p >= 'a' && *p <= 'z')))
        return 0;
    for (p++; *p != '\0'; p++) {
        if (!((*p >= 'A' && *p <= 'Z') || (*p >= 'a' && *p <= 'z') ||
              (*p >= '0' && *p <= '9') || *p == '_'))
            return 0;
    }

    for (index = 0; keywords[index] != NULL; index++) {
        if (strcmp(name, keywords[index]) == 0)
            return 0;
    }

    return 1;
}

/* Reject token names that would collide with declarations in the parser. */
static void
validate_token_name(const char *name)
{
    static const char * const reserved[] = {
        "YYSTYPE", "yylval", "yyparse", "yyerror", "yyini", "yyntoks",
        "yyr1", "yyr2", "yyadef", "yygdef", "yyadsp", "yygdsp", "yyact",
        "yychk", "yytrns", "yyidtoks", "yyidtokn", "yykw", "yytokn",
        "yytranslate", "yyappend", "yysyntax_error", "main", NULL
    };
    size_t index;

    if (!is_c_identifier(name))
        fatal_error("token name '%s' is not a valid C identifier", name);
    for (index = 0; reserved[index] != NULL; index++) {
        if (strcmp(name, reserved[index]) == 0)
            fatal_error("token name '%s' is reserved by the parser runtime", name);
    }
    if (strcmp(name, lexer_function_name) == 0)
        fatal_error("token name '%s' conflicts with the lexer function", name);
}

/* Validate generated C names before opening or truncating output files. */
static void
validate_all_token_names(void)
{
    int token;

    for (token = 1; token < terminal_count; token++) {
        if (symbol_info[token].name[0] != '\'')
            validate_token_name(symbol_info[token].name);
    }
}

/* Emit arbitrary token text as a correctly escaped C string literal. */
static void
emit_c_string(FILE *output, const char *text)
{
    const unsigned char *p;

    fputc('"', output);
    for (p = (const unsigned char *)text; *p != '\0'; p++) {
        switch (*p) {
        case '\\': fputs("\\\\", output); break;
        case '"':  fputs("\\\"", output); break;
        case '\n': fputs("\\n", output); break;
        case '\r': fputs("\\r", output); break;
        case '\t': fputs("\\t", output); break;
        default:
            if (*p < 32 || *p >= 127)
                fprintf(output, "\\%03o", (unsigned int)*p);
            else
                fputc(*p, output);
            break;
        }
    }
    fputc('"', output);
}

/* Emit named tokens as ordinary C enum constants. */
static void
emit_token_enum(FILE *f)
{
    int n, value, any;

    value = 128;
    any = 0;
    for (n=1; n<terminal_count; n++) {
        if (symbol_info[n].name[0]=='\'')
            continue;
        validate_token_name(symbol_info[n].name);
        if (!any)
            fputs("enum {\n", f);
        fprintf(f, "\t%s = %d,\n", symbol_info[n].name, value++);
        any = 1;
    }
    if (any)
        fputs("};\n\n", f);
}

/* Emit the YYSTYPE declaration needed before the user prologue. */
static void
emit_value_type_forward(FILE *f)
{
    if (has_union_type)
        fputs("typedef union YYSTYPE YYSTYPE;\n", f);
    else
        fputs("typedef int YYSTYPE;\n", f);
}

/* Emit YYSTYPE's complete declaration into the optional header. */
static void
emit_value_type_declaration(FILE *f)
{
    if (has_union_type)
        fprintf(f, "typedef union YYSTYPE %s YYSTYPE;\n", union_definition);
    else
        fputs("typedef int YYSTYPE;\n", f);
}

/* Emit the %union body into the generated parser source. */
static void
emit_value_type_definition(FILE *f)
{
    if (has_union_type)
        fprintf(f, "union YYSTYPE %s;\n", union_definition);
}

/* Copy the saved %{ ... %} block into the parser after token enums. */
static void
emit_user_prologue(void)
{
    int c;

    if (fseek(prologue_temp_file, 0, SEEK_SET) != 0)
        fatal_error("cannot rewind temporary prologue file");
    while ((c = fgetc(prologue_temp_file)) != EOF)
        fputc(c, parser_output);
    if (ferror(prologue_temp_file))
        fatal_error("cannot read temporary prologue file");
    fputc('\n', parser_output);
    {
        FILE *temporary = prologue_temp_file;
        prologue_temp_file = NULL;
        if (fclose(temporary) != 0)
            fatal_error("cannot close temporary prologue file");
    }
}

/* Decode a single-character C grammar literal into its ASCII value. */
static int
character_token_value(const char *name)
{
    const unsigned char *p = (const unsigned char *)name;
    unsigned long value;
    int digits;

    if (p[0] != '\'' || p[1] == '\0')
        fatal_error("malformed character token '%s'", name);
    p++;

    if (*p != '\\') {
        value = *p++;
    } else {
        p++;
        switch (*p++) {
        case 'a': value = '\a'; break;
        case 'b': value = '\b'; break;
        case 'f': value = '\f'; break;
        case 'n': value = '\n'; break;
        case 'r': value = '\r'; break;
        case 't': value = '\t'; break;
        case 'v': value = '\v'; break;
        case '\\': value = '\\'; break;
        case '\'': value = '\''; break;
        case '"': value = '"'; break;
        case '?': value = '?'; break;
        case 'x':
            value = 0;
            digits = 0;
            while (isxdigit(*p)) {
                int digit = isdigit(*p) ? *p - '0' :
                    (tolower(*p) - 'a' + 10);
                value = value * 16 + (unsigned long)digit;
                p++;
                digits++;
                if (value > 255)
                    fatal_error("character token value exceeds one byte");
            }
            if (digits == 0)
                fatal_error("hexadecimal character escape has no digits");
            break;
        default:
            if (p[-1] < '0' || p[-1] > '7')
                fatal_error("unsupported escape in character token '%s'", name);
            value = (unsigned long)(p[-1] - '0');
            digits = 1;
            while (digits < 3 && *p >= '0' && *p <= '7') {
                value = value * 8 + (unsigned long)(*p - '0');
                p++;
                digits++;
            }
            break;
        }
    }

    if (*p != '\'' || p[1] != '\0')
        fatal_error("character token '%s' must contain exactly one character", name);
    if (value >= 128)
        fatal_error("character token '%s' is outside the supported ASCII range", name);
    return (int)value;
}

/*
 * Derive a stable header-guard suffix from the output prefix.  A hash keeps
 * guards valid C identifiers even when the user chooses a path containing
 * punctuation or directory separators.
 */
static unsigned long
header_guard_hash(const char *text)
{
    const unsigned char *character;
    uint32_t hash = 2166136261u;

    for (character = (const unsigned char *)text; *character != '\0'; character++) {
        hash ^= *character;
        hash *= 16777619u;
    }
    return (unsigned long)hash;
}

/* Emit the conventional one-time inclusion guard for the optional header. */
static void
emit_header_guard(FILE *header, int opening)
{
    unsigned long hash = header_guard_hash(output_prefix);

    if (opening) {
        fprintf(header,
                "#ifndef MINIYACC_GENERATED_HEADER_%08lX\n"
                "#define MINIYACC_GENERATED_HEADER_%08lX\n\n",
                hash, hash);
    } else {
        fprintf(header, "\n#endif /* MINIYACC_GENERATED_HEADER_%08lX */\n", hash);
    }
}

/* Emit token/type declarations, parse tables and parser metadata. */
static void
emit_parser_tables(void)
{
    int *o, n, m;

    emit_token_enum(parser_output);
    if (header_output_stream) {
        emit_header_guard(header_output_stream, 1);
        emit_token_enum(header_output_stream);
    }
    emit_value_type_forward(parser_output);
    if (header_output_stream)
        emit_value_type_declaration(header_output_stream);
    emit_user_prologue();
    emit_value_type_definition(parser_output);
    fprintf(parser_output, "extern int %s(void);\n", lexer_function_name);
    fprintf(parser_output, "static const int yyini = %d;\n", initial_state->state_number-1);
    fprintf(parser_output, "static const int yyntoks = %d;\n", terminal_count);
    {
        size_t output_capacity = (size_t)production_count + (size_t)state_count + (size_t)symbol_count;
        size_t token_map_capacity = (size_t)128 + (size_t)terminal_count;
        if (output_capacity < token_map_capacity)
            output_capacity = token_map_capacity;
        o = allocate_zeroed(output_capacity, sizeof o[0]);
    }
    for (n=0; n<production_count; n++)
        o[n] = rhs_length(productions[n].right_hand_side);
    emit_integer_array("yyr1", o, production_count);
    for (n=0; n<production_count; n++)
        o[n] = productions[n].left_hand_side-MAX_TERMINALS;
    emit_integer_array("yyr2", o, production_count);
    for (n=0; n<state_count; n++)
        o[n] = action_rows[n].default_value;
    emit_integer_array("yyadef", o, state_count);
    for (n=0; n<symbol_count-MAX_TERMINALS; n++) {
        o[n] = goto_rows[n].default_value;
        assert(o[n]>0 || o[n]==-1);
        if (o[n]>0)
            o[n]--;
    }
    emit_integer_array("yygdef", o, symbol_count-MAX_TERMINALS);
    emit_integer_array("yyadsp", action_displacements, state_count);
    emit_integer_array("yygdsp", goto_displacements, symbol_count-MAX_TERMINALS);
    for (n=0; n<packed_table_size; n++)
        if (packed_action_values[n]>=0)
            packed_action_values[n]--;
    emit_integer_array("yyact", packed_action_values, packed_table_size);
    emit_integer_array("yychk", packed_check_values, packed_table_size);
    /* External lexer values are ASCII characters or enum values beginning
     * at 128.  Unassigned character values must not silently become EOF. */
    for (n = 0; n < 128; n++)
        o[n] = -1;
    o[0] = 0; /* The conventional end-of-input token. */
    for (m = 0; m < terminal_count; m++) {
        if (symbol_info[m].name[0] == '\'') {
            int character_value = character_token_value(symbol_info[m].name);
            if (o[character_value] != -1)
                fatal_error("duplicate character token '%s'", symbol_info[m].name);
            o[character_value] = m;
        }
    }
    m = 128;
    for (n=1; n<terminal_count; n++) {
        if (symbol_info[n].name[0]=='\'')
            continue;
        o[m++] = n;
    }
    emit_integer_array("yytrns", o, m);
    /* Emit the keyword/identifier fallback metadata used by the parser
     * runtime when a keyword is also valid as an identifier in context. */
    {
        int i;
        fprintf(parser_output, "static const int yyidtoks[%d] = {",
                identifier_token_count ? identifier_token_count : 1);
        if (identifier_token_count == 0)
            fputc('0', parser_output);
        for (i=0; i<identifier_token_count; i++)
            fprintf(parser_output, "%s%d", i?",":"", identifier_tokens[i]);
        fprintf(parser_output, "};\n");
        fprintf(parser_output, "static const int yyidtokn = %d;\n", identifier_token_count);
        for (n=0; n<terminal_count; n++) {
            if (symbol_info[n].is_keyword)
                o[n] = 1; /* explicitly marked */
            else if (n == 0)
                o[n] = 0; /* $ end token */
            else if (symbol_info[n].name[0] == '\'')
                o[n] = 0; /* character literal */
            else {
                /* check if this token is one of the id tokens */
                int isid = 0;
                for (i=0; i<identifier_token_count; i++)
                    if (n == identifier_tokens[i]) { isid = 1; break; }
                o[n] = isid ? 0 : 1; /* id tokens not eligible */
            }
        }
        emit_integer_array("yykw", o, terminal_count);
    }
    /* emit token name table for error messages */
    fprintf(parser_output, "static const char * const yytokn[] = {\n");
    for (n=0; n<terminal_count; n++) {
        fputs("\t", parser_output);
        if (symbol_info[n].name[0])
            emit_c_string(parser_output, symbol_info[n].name);
        else
            emit_c_string(parser_output, "$end");
        fputs(",\n", parser_output);
    }
    fprintf(parser_output, "};\n");
    if (header_output_stream) {
        fprintf(header_output_stream, "extern int %s(void);\n", lexer_function_name);
        fputs("int yyparse(void);\n", header_output_stream);
        fputs("extern YYSTYPE yylval;\n", header_output_stream);
        fputs("void yyerror(const char *message);\n", header_output_stream);
        emit_header_guard(header_output_stream, 0);
    }
    free(o);
}

/* Write productions, LR states and actions to the optional report. */
static void
emit_state_report(void)
{
    LRItem *t;
    SymbolId *s1;
    int n, m, d, action;
    Production *r;
    ParseTableRow *ar;

    if (!report_output)
        return;
    for (r=productions; r-productions<production_count; r++) {
        fprintf(report_output, "\n%03d: %s ->", (int)(r-productions), symbol_info[r->left_hand_side].name);
        for (s1=r->right_hand_side; *s1!=SYMBOL_END; s1++)
            fprintf(report_output, " %s", symbol_info[*s1].name);
    }
    fprintf(report_output, "\n");
    for (m=0; m<state_count; m++) {
        fprintf(report_output, "\nState %d:\n", m);
        for (t=states[m]->items; t-states[m]->items<states[m]->item_count; t++) {
            r = t->production;
            d = t->dot_position;
            if (d==0 && t!=states[m]->items)
                continue;
            fprintf(report_output, "  %s ->", symbol_info[r->left_hand_side].name);
            for (s1=r->right_hand_side; *s1!=SYMBOL_END; s1++, d--)
                fprintf(report_output, " %s%s", d ? "" : ". ", symbol_info[*s1].name);
            if (!d)
                fprintf(report_output, " .");
            fprintf(report_output, "\n");
        }
        fprintf(report_output, "\n");
        ar = &action_rows[m];
        for (n=0; n<terminal_count; n++) {
            action = ar->entries[n];
            if (!action)
                continue;
            if (action==-1)
                fprintf(report_output, "  %s error (nonassoc)\n", symbol_info[n].name);
            else if (action<0)
                fprintf(report_output, "  %s reduce with rule %d\n", symbol_info[n].name, map_reduce_action(action));
            else
                fprintf(report_output, "  %s shift and go to %d\n", symbol_info[n].name, action-1);
        }
        if (ar->default_value != -1)
            fprintf(report_output, "  * reduce with rule %d\n", ar->default_value);
    }
}

/* -------------------------------------------------------------------------
 * Grammar-file lexer
 * ------------------------------------------------------------------------- */
enum {
    GRAMMAR_IDENTIFIER,
    GRAMMAR_CHARACTER_LITERAL, /* 'c' */
    GRAMMAR_SECTION_SEPARATOR, /* %% */
    GRAMMAR_USER_PROLOGUE, /* %{ */
    GRAMMAR_TYPE_OPEN, /* < */
    GRAMMAR_TYPE_CLOSE, /* > */
    GRAMMAR_SEMICOLON, /* ; */
    GRAMMAR_ALTERNATIVE_SEPARATOR, /* | */
    GRAMMAR_COLON, /* : */
    GRAMMAR_CODE_BLOCK_OPEN, /* { */
    DIRECTIVE_UNION,
    DIRECTIVE_TYPE,
    DIRECTIVE_TOKEN,
    DIRECTIVE_RIGHT,
    DIRECTIVE_LEFT,
    DIRECTIVE_NONASSOC,
    DIRECTIVE_PRECEDENCE,
    DIRECTIVE_START,
    DIRECTIVE_KEYWORD, /* %keyword */
    DIRECTIVE_IDENTIFIER, /* %identifier */
    DIRECTIVE_LEXICAL, /* %lexical */
    GRAMMAR_END_OF_FILE
};

static const struct {
    const char *name;
    int token_kind;
} grammar_directives[] = {
    { "%%", GRAMMAR_SECTION_SEPARATOR },
    { "%union", DIRECTIVE_UNION },
    { "%type", DIRECTIVE_TYPE },
    { "%token", DIRECTIVE_TOKEN },
    { "%right", DIRECTIVE_RIGHT },
    { "%left", DIRECTIVE_LEFT },
    { "%nonassoc", DIRECTIVE_NONASSOC },
    { "%prec", DIRECTIVE_PRECEDENCE },
    { "%start", DIRECTIVE_START },
    { "%keyword", DIRECTIVE_KEYWORD },
    { "%identifier", DIRECTIVE_IDENTIFIER },
    { "%lexical", DIRECTIVE_LEXICAL },
    { 0, 0 }
};

static char grammar_lexeme[IDENTIFIER_CAPACITY];

/* -------------------------------------------------------------------------
 * Grammar-file lexer implementation
 * ------------------------------------------------------------------------- */
/* Return true when c may occur inside a grammar identifier. */
static int
is_grammar_name_char(int c)
{
    return c != EOF &&
        (isalnum((unsigned char)c) || c == '_' || c == '%' || c == '.');
}

/* Skip whitespace and C comments, returning the next grammar character. */
static int
skip_grammar_space(void)
{
    int c;

    for (;;) {
        c = fgetc(grammar_input);
        if (c == EOF)
            return EOF;
        if (isspace((unsigned char)c)) {
            if (c == '\n')
                source_line++;
            continue;
        }
        if (c != '/')
            return c;

        {
            int next = fgetc(grammar_input);
            if (next == '*') {
                int previous = 0;
                for (;;) {
                    c = fgetc(grammar_input);
                    if (c == EOF)
                        fatal_error("unterminated block comment");
                    if (c == '\n')
                        source_line++;
                    if (previous == '*' && c == '/')
                        break;
                    previous = c;
                }
                continue;
            }
            if (next == '/') {
                do {
                    c = fgetc(grammar_input);
                } while (c != EOF && c != '\n');
                if (c == '\n')
                    source_line++;
                continue;
            }
            if (next != EOF)
                ungetc(next, grammar_input);
            return '/';
        }
    }
}

/* Read the next declaration/production token from the grammar file. */
static int
next_grammar_token(void)
{
    int c;
    int n;
    char *out;

    c = skip_grammar_space();
    if (c == EOF)
        return GRAMMAR_END_OF_FILE;

    switch (c) {
    case '<': return GRAMMAR_TYPE_OPEN;
    case '>': return GRAMMAR_TYPE_CLOSE;
    case ';': return GRAMMAR_SEMICOLON;
    case '|': return GRAMMAR_ALTERNATIVE_SEPARATOR;
    case ':': return GRAMMAR_COLON;
    case '{': return GRAMMAR_CODE_BLOCK_OPEN;
    case '\'': {
        size_t length = 0;
        int character;

        grammar_lexeme[length++] = '\'';
        character = fgetc(grammar_input);
        if (character == EOF || character == '\n' || character == '\r')
            fatal_error("unterminated character token");
        if (character == '\\') {
            int escape = fgetc(grammar_input);
            if (escape == EOF || escape == '\n' || escape == '\r')
                fatal_error("unterminated escape in character token");
            grammar_lexeme[length++] = '\\';
            grammar_lexeme[length++] = (char)escape;
            if (escape == 'x') {
                while (isxdigit((unsigned char)(character = fgetc(grammar_input)))) {
                    if (length >= sizeof grammar_lexeme - 2)
                        fatal_error("character token is too long");
                    grammar_lexeme[length++] = (char)character;
                }
                if (character != '\'')
                    fatal_error("unterminated hexadecimal character token");
                grammar_lexeme[length++] = '\'';
                grammar_lexeme[length] = '\0';
                return GRAMMAR_CHARACTER_LITERAL;
            }
            if (escape >= '0' && escape <= '7') {
                int digits = 1;
                while (digits < 3) {
                    character = fgetc(grammar_input);
                    if (character == '\'')
                        break;
                    if (character < '0' || character > '7')
                        fatal_error("invalid octal character token");
                    grammar_lexeme[length++] = (char)character;
                    digits++;
                }
                if (digits == 3)
                    character = fgetc(grammar_input);
                if (character != '\'')
                    fatal_error("invalid octal character token");
            } else if (fgetc(grammar_input) != '\'') {
                fatal_error("invalid character token; expected one character in quotes");
            }
        } else {
            grammar_lexeme[length++] = (char)character;
            if (fgetc(grammar_input) != '\'')
                fatal_error("invalid character token; expected one character in quotes");
        }
        grammar_lexeme[length++] = '\'';
        grammar_lexeme[length] = '\0';
        return GRAMMAR_CHARACTER_LITERAL;
    }
    default:
        break;
    }

    out = grammar_lexeme;
    while (is_grammar_name_char(c)) {
        if ((size_t)(out - grammar_lexeme) >= sizeof grammar_lexeme - 1)
            fatal_error("grammar identifier is too long");
        *out++ = (char)c;
        c = fgetc(grammar_input);
    }

    if (out == grammar_lexeme)
        fatal_error("invalid character in grammar");
    *out = '\0';

    if (strcmp(grammar_lexeme, "%") == 0 && c == '{')
        return GRAMMAR_USER_PROLOGUE;

    if (c != EOF)
        ungetc(c, grammar_input);

    for (n = 0; grammar_directives[n].name != NULL; n++) {
        if (strcmp(grammar_lexeme, grammar_directives[n].name) == 0)
            return grammar_directives[n].token_kind;
    }
    return GRAMMAR_IDENTIFIER;
}

/* Append one byte to a dynamically growing source-code buffer. */
static void
append_code_char(char **buffer, size_t *length, size_t *capacity, int c)
{
    if (*length + 1 >= *capacity) {
        size_t new_capacity = *capacity * 2;
        char *new_buffer;

        if (new_capacity <= *capacity)
            fatal_error("code block is too large");
        new_buffer = realloc(*buffer, new_capacity);
        if (new_buffer == NULL)
            fatal_error("out of memory while reading code block");
        *buffer = new_buffer;
        *capacity = new_capacity;
    }

    (*buffer)[(*length)++] = (char)c;
}

/*
 * Read a balanced C block.  Braces inside strings, character literals,
 * line comments and block comments do not affect the nesting depth.
 * The returned buffer includes the opening and closing braces.
 */
static char *
read_code_block(void)
{
    enum CodeMode {
        CODE_NORMAL,
        CODE_STRING,
        CODE_CHARACTER,
        CODE_LINE_COMMENT,
        CODE_BLOCK_COMMENT
    };
    enum CodeMode mode = CODE_NORMAL;
    size_t capacity = 128;
    size_t length = 0;
    int depth = 1;
    int escaped = 0;
    int previous = 0;
    char *buffer = malloc(capacity);

    if (buffer == NULL)
        fatal_error("out of memory while reading code block");

    append_code_char(&buffer, &length, &capacity, '{');

    while (depth > 0) {
        int c = fgetc(grammar_input);
        if (c == EOF) {
            free(buffer);
            fatal_error("unclosed C code block");
        }
        if (c == '\n')
            source_line++;

        append_code_char(&buffer, &length, &capacity, c);

        switch (mode) {
        case CODE_STRING:
        case CODE_CHARACTER:
            if (escaped) {
                escaped = 0;
            } else if (c == '\\') {
                escaped = 1;
            } else if ((mode == CODE_STRING && c == '"') ||
                       (mode == CODE_CHARACTER && c == '\'')) {
                mode = CODE_NORMAL;
            }
            break;

        case CODE_LINE_COMMENT:
            if (c == '\n')
                mode = CODE_NORMAL;
            break;

        case CODE_BLOCK_COMMENT:
            if (previous == '*' && c == '/')
                mode = CODE_NORMAL;
            previous = c;
            break;

        case CODE_NORMAL:
            if (c == '/') {
                int next = fgetc(grammar_input);
                if (next == '/' || next == '*') {
                    append_code_char(&buffer, &length, &capacity, next);
                    mode = (next == '/') ? CODE_LINE_COMMENT : CODE_BLOCK_COMMENT;
                    previous = 0;
                } else if (next != EOF) {
                    ungetc(next, grammar_input);
                }
            } else if (c == '"') {
                mode = CODE_STRING;
                escaped = 0;
            } else if (c == '\'') {
                mode = CODE_CHARACTER;
                escaped = 0;
            } else if (c == '{') {
                depth++;
            } else if (c == '}') {
                depth--;
            }
            break;
        }
    }

    append_code_char(&buffer, &length, &capacity, '\0');
    return buffer;
}

/* -------------------------------------------------------------------------
 * Grammar declarations and productions
 * ------------------------------------------------------------------------- */
/* Parse an optional <union_member> tag before a declaration. */
static int
read_type_tag(char *type)
{
    int tk;

    tk = next_grammar_token();
    if (tk==GRAMMAR_TYPE_OPEN) {
        if (next_grammar_token()!=GRAMMAR_IDENTIFIER)
            fatal_error("syntax error, ident expected after <");
        strcpy(type, grammar_lexeme);
        if (!is_c_identifier(type))
            fatal_error("semantic value tag '%s' is not a valid C member name", type);
        if (next_grammar_token()!=GRAMMAR_TYPE_CLOSE)
            fatal_error("syntax error, unclosed <");
        return next_grammar_token();
    } else {
        type[0] = 0;
        return tk;
    }
}

/* Look up a symbol name; optionally create a non-terminal. */
static SymbolId
find_symbol(char *name, int add)
{
    int n;

    if (strlen(name) >= IDENTIFIER_CAPACITY)
        fatal_error("symbol name is too long");

    for (n=0; n<symbol_count; n++) {
        if (n == terminal_count) {
            if (name[0]=='\'') {
                if (terminal_count>=MAX_TERMINALS)
                    fatal_error("too many tokens");
                terminal_count++;
                strcpy(symbol_info[n].name, name);
                return n;
            }
            n = MAX_TERMINALS;
        }
        if (strcmp(symbol_info[n].name, name)==0)
            return n;
    }
    if (add) {
        if (symbol_count>=MAX_TERMINALS+MAX_NONTERMINALS)
            fatal_error("too many non-terminals");
        strcpy(symbol_info[symbol_count].name, name);
        return symbol_count++;
    } else
        return symbol_count;
}

/* Parse declarations up to the %% delimiter. */
static void
parse_declarations(void)
{
    int grammar_token;
    int precedence_level;
    int precedence;
    Associativity associativity;
    int character;
    int next_character;
    int symbol;
    SymbolInfo *si;
    char type[IDENTIFIER_CAPACITY];

    strcpy(symbol_info[0].name, "$");
    terminal_count = 1;
    strcpy(symbol_info[FIRST_NONTERMINAL].name, "@start");
    symbol_count = MAX_TERMINALS+1;
    start_symbol = SYMBOL_END;
    precedence_level = 0;
    grammar_token = next_grammar_token();
    for (;;)
        switch (grammar_token) {
            case DIRECTIVE_START:
                grammar_token = next_grammar_token();
                if (grammar_token!=GRAMMAR_IDENTIFIER)
                    fatal_error("syntax error, ident expected after %start");
                start_symbol = find_symbol(grammar_lexeme, 1);
                if (start_symbol<terminal_count)
                    fatal_error("%start cannot specify a token");
                grammar_token = next_grammar_token();
                break;
            case DIRECTIVE_UNION:
                grammar_token = next_grammar_token();
                if (grammar_token!=GRAMMAR_CODE_BLOCK_OPEN)
                    fatal_error("syntax error, { expected after %union");
                if (has_union_type)
                    fatal_error("only one %union declaration is allowed");
                union_definition = read_code_block();
                has_union_type = 1;
                grammar_token = next_grammar_token();
                break;
            case DIRECTIVE_LEFT:
                precedence = ++precedence_level;
                associativity = ASSOC_LEFT;
                goto addtoks;
            case DIRECTIVE_RIGHT:
                precedence = ++precedence_level;
                associativity = ASSOC_RIGHT;
                goto addtoks;
            case DIRECTIVE_NONASSOC:
                precedence = ++precedence_level;
                associativity = ASSOC_NONASSOC;
                goto addtoks;
            case DIRECTIVE_KEYWORD:
                /* like %token but marks tokens as keywords */
                precedence = 0;
                associativity = ASSOC_NONE;
                grammar_token = read_type_tag(type);
                while (grammar_token==GRAMMAR_IDENTIFIER || grammar_token==GRAMMAR_CHARACTER_LITERAL) {
                    symbol = find_symbol(grammar_lexeme, 0);
                    if (symbol>=MAX_TERMINALS && symbol<symbol_count)
                        fatal_error("non-terminal redeclared as token");
                    if (symbol==symbol_count) {
                        if (terminal_count>=MAX_TERMINALS)
                            fatal_error("too many tokens");
                        symbol = terminal_count++;
                    }
                    si = &symbol_info[symbol];
                    strcpy(si->name, grammar_lexeme);
                    strcpy(si->type, type);
                    si->precedence = precedence;
                    si->associativity = associativity;
                    si->is_keyword = 1;
                    grammar_token = next_grammar_token();
                }
                break;
            case DIRECTIVE_IDENTIFIER:
                /* %identifier <token1> [token2] ... */
                grammar_token = next_grammar_token();
                if (grammar_token!=GRAMMAR_IDENTIFIER)
                    fatal_error("syntax error, ident expected after %identifier");
                while (grammar_token==GRAMMAR_IDENTIFIER) {
                    symbol = find_symbol(grammar_lexeme, 0);
                    if (symbol>=symbol_count)
                        fatal_error("unknown token in %identifier");
                    if (symbol>=terminal_count)
                        fatal_error("%identifier must name a token, not a non-terminal");
                    if (identifier_token_count>=MAX_RHS_LENGTH)
                        fatal_error("too many identifier tokens");
                    identifier_tokens[identifier_token_count++] = symbol;
                    grammar_token = next_grammar_token();
                }
                break;
            case DIRECTIVE_LEXICAL:
                /* %lexical <function_name> */
                grammar_token = next_grammar_token();
                if (grammar_token!=GRAMMAR_IDENTIFIER)
                    fatal_error("syntax error, ident expected after %lexical");
                if (!is_c_identifier(grammar_lexeme))
                    fatal_error("lexer function name '%s' is not a valid C identifier", grammar_lexeme);
                strcpy(lexer_function_name, grammar_lexeme);
                grammar_token = next_grammar_token();
                break;
            case DIRECTIVE_TOKEN:
                precedence = 0;
                associativity = ASSOC_NONE;
addtoks:
                grammar_token = read_type_tag(type);
                while (grammar_token==GRAMMAR_IDENTIFIER || grammar_token==GRAMMAR_CHARACTER_LITERAL) {
                    symbol = find_symbol(grammar_lexeme, 0);
                    if (symbol>=MAX_TERMINALS && symbol<symbol_count)
                        fatal_error("non-terminal redeclared as token");
                    if (symbol==symbol_count) {
                        if (terminal_count>=MAX_TERMINALS)
                            fatal_error("too many tokens");
                        symbol = terminal_count++;
                    }
                    si = &symbol_info[symbol];
                    strcpy(si->name, grammar_lexeme);
                    strcpy(si->type, type);
                    si->precedence = precedence;
                    si->associativity = associativity;
                    grammar_token = next_grammar_token();
                }
                break;
            case DIRECTIVE_TYPE:
                grammar_token = read_type_tag(type);
                if (type[0]==0)
                    fatal_error("syntax error, type expected");
                while (grammar_token==GRAMMAR_IDENTIFIER) {
                    symbol = find_symbol(grammar_lexeme, 1);
                    if (symbol<terminal_count)
                        fatal_error("token redeclared as non-terminal");
                    if (symbol==symbol_count) {
                        symbol_count++;
                    }
                    si = &symbol_info[symbol];
                    strcpy(si->name, grammar_lexeme);
                    strcpy(si->type, type);
                    grammar_token = next_grammar_token();
                }
                break;
            case GRAMMAR_USER_PROLOGUE:
                for (;;) {
                    character = fgetc(grammar_input);
                    if (character == EOF)
                        fatal_error("syntax error, unclosed %{");
                    if (character == '%') {
                        next_character = fgetc(grammar_input);
                        if (next_character == '}') {
                            fputc('\n', prologue_temp_file);
                            break;
                        }
                        ungetc(next_character, grammar_input);
                    }
                    if (character == '\n')
                        source_line++;
                    fputc(character, prologue_temp_file);
                }
                grammar_token = next_grammar_token();
                break;
            case GRAMMAR_SECTION_SEPARATOR:
                return;
            case GRAMMAR_END_OF_FILE:
                fatal_error("syntax error, unfinished declarations");
                break;
            default:
                fatal_error("syntax error, declaration expected");
        }
}

/* Parse productions and synthesize the augmented start production. */
static void
parse_productions(void)
{
    int grammar_token;
    SymbolId production_head, *p, s;
    Production *r;
    int midrule_counter = 0; /* counter for anonymous mid-rule nonterminals */

    for (;;) {
        grammar_token = next_grammar_token();
        if (grammar_token==GRAMMAR_SECTION_SEPARATOR || grammar_token==GRAMMAR_END_OF_FILE) {
            if (start_symbol==SYMBOL_END)
                fatal_error("syntax error, empty grammar");
            if (production_count >= MAX_PRODUCTIONS)
                fatal_error("too many productions, including augmented start rule");
            r = &productions[production_count++];
            r->left_hand_side = FIRST_NONTERMINAL;
            r->right_hand_side[0] = start_symbol;
            r->right_hand_side[1] = 0;
            r->right_hand_side[2] = SYMBOL_END;
            r->semantic_action = accept_action;
            qsort(productions, (size_t)production_count, sizeof productions[0], compare_productions_by_lhs);
            return;
        }
        if (grammar_token!=GRAMMAR_IDENTIFIER)
            fatal_error("syntax error, production rule expected");
        if (next_grammar_token()!=GRAMMAR_COLON)
            fatal_error("syntax error, colon expected after production's head");
        production_head = find_symbol(grammar_lexeme, 1);
        if (start_symbol==SYMBOL_END)
            start_symbol = production_head;
        do {
            if (production_count>=MAX_PRODUCTIONS-1)
                fatal_error("too many rules");
            r = &productions[production_count++];
            r->left_hand_side = production_head;
            r->semantic_action = 0;
            p = r->right_hand_side;
            grammar_token = next_grammar_token();
rhsloop:
            while (grammar_token==GRAMMAR_IDENTIFIER || grammar_token==GRAMMAR_CHARACTER_LITERAL || grammar_token==DIRECTIVE_PRECEDENCE) {
                if (grammar_token==DIRECTIVE_PRECEDENCE) {
                    grammar_token = next_grammar_token();
                    if (grammar_token!=GRAMMAR_IDENTIFIER
                            || (s=find_symbol(grammar_lexeme, 0))>=terminal_count)
                        fatal_error("token expected after %prec");
                    r->precedence = symbol_info[s].precedence;
                    grammar_token = next_grammar_token();
                    continue;
                }
                if (p - r->right_hand_side >= MAX_RHS_LENGTH - 1)
                    fatal_error("production rule too long");
                s = find_symbol(grammar_lexeme, 1);
                *p++ = s;
                if (s < terminal_count && symbol_info[s].precedence > 0)
                    r->precedence = symbol_info[s].precedence;
                grammar_token = next_grammar_token();
            }
            if (grammar_token==GRAMMAR_CODE_BLOCK_OPEN) {
                char *action_code;
                int action_line;

                action_line = source_line;
                action_code = read_code_block();
                grammar_token = next_grammar_token();
                if (grammar_token==GRAMMAR_IDENTIFIER || grammar_token==GRAMMAR_CHARACTER_LITERAL
                        || grammar_token==DIRECTIVE_PRECEDENCE || grammar_token==GRAMMAR_CODE_BLOCK_OPEN) {
                    /* Mid-rule action: desugar
                     * into @@N -> { action }
                     * and insert @@N into RHS. */
                    char midrule_name[IDENTIFIER_CAPACITY];
                    Production *midrule_production;

                    snprintf(midrule_name, sizeof midrule_name,
                            "@@%d", ++midrule_counter);
                    s = find_symbol(midrule_name, 1);
                    if (production_count>=MAX_PRODUCTIONS-1)
                        fatal_error("too many rules");
                    midrule_production = &productions[production_count++];
                    midrule_production->left_hand_side = s;
                    midrule_production->right_hand_side[0] = SYMBOL_END;
                    midrule_production->action_line = action_line;
                    midrule_production->semantic_action = action_code;
                    midrule_production->midrule_position = (int)(p - r->right_hand_side);
                    if (midrule_production->midrule_position > 0) {
                        midrule_production->midrule_rhs = allocate_zeroed((size_t)midrule_production->midrule_position,
                                sizeof(SymbolId));
                        memcpy(midrule_production->midrule_rhs, r->right_hand_side,
                                (size_t)midrule_production->midrule_position * sizeof(SymbolId));
                    }
                    if (p - r->right_hand_side >= MAX_RHS_LENGTH - 1)
                        fatal_error("production rule too long");
                    *p++ = s;
                    goto rhsloop;
                } else {
                    /* End-of-rule action */
                    r->action_line = action_line;
                    r->semantic_action = action_code;
                }
            }
            *p = SYMBOL_END;
        } while (grammar_token==GRAMMAR_ALTERNATIVE_SEPARATOR);
        if (grammar_token!=GRAMMAR_SEMICOLON)
            fatal_error("syntax error, ; or | expected");
    }
}

/* -------------------------------------------------------------------------
 * Semantic-action translation and parser source emission
 * ------------------------------------------------------------------------- */
/* Translate Yacc-style $ references in an action into C expressions. */
static void
emit_semantic_action(Production *r)
{
    long l;
    int i, ar;
    int c, digit;
    const char *p;
    const char *number;
    char *ty, tya[IDENTIFIER_CAPACITY];

    ar = rhs_length(r->right_hand_side);
    p = r->semantic_action;
    i = r->action_line;
    if (!p)
        return;
    while ((c=(unsigned char)*p++))
        switch (c) {
            case '\n':
                i++;
                /* fall through */
            default:
                fputc(c, parser_output);
                break;
            case '$':
                if (*p == '\0') {
                    fputc('$', parser_output);
                    break;
                }
                c = (unsigned char)*p++;
                if (c == '$') {
                    fprintf(parser_output, "yyval");
                    if (has_union_type) {
                        ty = symbol_info[r->left_hand_side].type;
                        if (!ty[0]) {
                            source_line = i;
                            fatal_error("$$ has no type");
                        }
                        fprintf(parser_output, ".%s", ty);
                    }
                }
                else if (c == '<') {
                    ty = tya;
                    while (is_grammar_name_char((unsigned char)*p) && ty-tya<IDENTIFIER_CAPACITY-1)
                        *ty++ = *p++;
                    *ty = 0;
                    if (!is_c_identifier(tya)) {
                        source_line = i;
                        fatal_error("invalid semantic value tag '%s'", tya);
                    }
                    if (*p++!='>') {
                        source_line = i;
                        fatal_error("unclosed tag field");
                    }
                    ty = tya;
                    c = *p++;
                    if (c == '$') {
                        fprintf(parser_output, "yyval.%s", ty);
                    } else {
                        if (!isdigit((unsigned char)c)) {
                            source_line = i;
                            fatal_error("number or $ expected after tag field");
                        }
                        goto readnum;
                    }
                }
                else if (isdigit(c)) {
                    ty = 0;
readnum:
                    /* Parse the decimal index directly.  This avoids passing
                     * a const action string to strtol() and detects overflow
                     * before multiplication can exceed the parser's index type. */
                    l = 0;
                    number = p - 1;
                    while (isdigit((unsigned char)*number)) {
                        digit = *number - '0';
                        if (l > (INT_MAX - digit) / 10) {
                            source_line = i;
                            fatal_error("semantic value index is too large");
                        }
                        l = l * 10 + digit;
                        number++;
                    }
                    p = number;
                    if (r->midrule_position) {
                        /* mid-rule action: $N accesses
                         * enclosing rule's Nth symbol;
                         * valid range is 1..midrule_position. */
                        if (l > r->midrule_position) {
                            source_line = i;
                            fatal_error("invalid $n in mid-rule action");
                        }
                        fprintf(parser_output, "ps[%d].val",
                                (int)l - r->midrule_position);
                    } else {
                        if (l > ar) {
                            source_line = i;
                            fatal_error("invalid $n");
                        }
                        fprintf(parser_output, "ps[%d].val", (int)l);
                    }
                    if (has_union_type) {
                        if (!ty && l>0) {
                            if (r->midrule_position && r->midrule_rhs)
                                ty = symbol_info[r->midrule_rhs[l-1]].type;
                            else
                                ty = symbol_info[r->right_hand_side[l-1]].type;
                        }
                        if (!ty || !ty[0]) {
                            source_line = i;
                            fatal_error("$n has no type");
                        }
                        fprintf(parser_output, ".%s", ty);
                    }
                }
                else {
                    fputc('$', parser_output);
                    fputc(c, parser_output);
                }
        }
    fputs("\n", parser_output);
}

/* Emit the parser skeleton, semantic-action cases and user epilogue. */
static void
emit_parser_runtime(void)
{
    const char **line;
    Production *rule;
    int rule_number;
    int c;

    for (line = runtime_prefix_lines; *line != NULL; line++) {
        if (strstr(*line, "yytrns[YYLEX()]") != NULL)
            fprintf(parser_output, "\ttk = yytranslate(%s());\n", lexer_function_name);
        else
            fputs(*line, parser_output);
    }

    for (rule_number = 0; rule_number < production_count; rule_number++) {
        fprintf(parser_output, "\tcase %d:\n", rule_number);
        rule = &productions[rule_number];
        emit_semantic_action(rule);
        fputs("\t\tbreak;\n", parser_output);
    }

    for (line = runtime_suffix_lines; *line != NULL; line++)
        fputs(*line, parser_output);

    while ((c = fgetc(grammar_input)) != EOF)
        fputc(c, parser_output);
}

/* -------------------------------------------------------------------------
 * Command-line handling and program entry point
 * ------------------------------------------------------------------------- */
/* Print command-line syntax. */
static void
print_usage(FILE *stream)
{
    fprintf(stream,
        "Usage: %s [-v] [-d] [-b PREFIX] GRAMMAR\n"
        "       %s [-h | --help]\n\n"
        "Options:\n"
        "  -v          write the LR state/conflict report (PREFIX.output)\n"
        "  -d          write token and parser declarations (PREFIX.tab.h)\n"
        "  -b PREFIX   choose output filename prefix (default: y)\n"
        "  -h, --help  display this help text\n",
        program_name, program_name);
}

/* Build PREFIX + SUFFIX with overflow-safe allocation. */
static char *
make_output_path(const char *prefix, const char *suffix)
{
    size_t prefix_length = strlen(prefix);
    size_t suffix_length = strlen(suffix);
    char *path;

    if (prefix_length > SIZE_MAX - suffix_length - 1)
        fatal_error("output filename is too long");
    path = allocate_zeroed(prefix_length + suffix_length + 1, 1);
    memcpy(path, prefix, prefix_length);
    memcpy(path + prefix_length, suffix, suffix_length + 1);
    return path;
}

/* Open an output file and report the full path if creation fails. */
static FILE *
open_output_file(const char *prefix, const char *suffix)
{
    char *path = make_output_path(prefix, suffix);
    FILE *stream;

    if (grammar_filename != NULL && strcmp(path, grammar_filename) == 0)
        fatal_error("refusing to overwrite grammar input '%s'", path);
    stream = fopen(path, "w");
    if (stream == NULL)
        fatal_error("cannot create '%s': %s", path, strerror(errno));
    free(path);
    return stream;
}

/* Close all open streams quietly when an unrecoverable error occurs. */
static void
close_open_streams(void)
{
    FILE *stream;

    stream = grammar_input; grammar_input = NULL; if (stream != NULL) fclose(stream);
    stream = parser_output; parser_output = NULL; if (stream != NULL) fclose(stream);
    stream = report_output; report_output = NULL; if (stream != NULL) fclose(stream);
    stream = header_output_stream; header_output_stream = NULL; if (stream != NULL) fclose(stream);
    stream = prologue_temp_file; prologue_temp_file = NULL; if (stream != NULL) fclose(stream);
}

/* Parse options, validate positional arguments and open the working files. */
static void
initialize_generator(int argc, char **argv)
{
    const char *prefix = "y";
    const char *grammar = NULL;
    int verbose = 0;
    int write_header = 0;
    int options_enabled = 1;
    int argument_index;

    program_name = (argc > 0 && argv[0] != NULL) ? argv[0] : "miniyacc";

    for (argument_index = 1; argument_index < argc; argument_index++) {
        const char *argument = argv[argument_index];

        if (options_enabled && strcmp(argument, "--") == 0) {
            options_enabled = 0;
            continue;
        }
        if (options_enabled && (strcmp(argument, "--help") == 0 ||
                                strcmp(argument, "-h") == 0)) {
            print_usage(stdout);
            exit(EXIT_SUCCESS);
        }
        if (options_enabled && argument[0] == '-' && argument[1] != '\0') {
            const char *option;

            for (option = argument + 1; *option != '\0'; option++) {
                switch (*option) {
                case 'v':
                    verbose = 1;
                    break;
                case 'd':
                    write_header = 1;
                    break;
                case 'b':
                    if (option[1] != '\0') {
                        prefix = option + 1;
                    } else {
                        if (argument_index + 1 >= argc)
                            fatal_error("option -b requires an output prefix");
                        prefix = argv[++argument_index];
                    }
                    if (prefix[0] == '\0')
                        fatal_error("output prefix must not be empty");
                    option += strlen(option + 1);
                    break;
                default:
                    print_usage(stderr);
                    fatal_error("unknown option '-%c'", *option);
                }
            }
            continue;
        }

        if (grammar != NULL)
            fatal_error("exactly one grammar file must be specified");
        grammar = argument;
    }

    if (grammar == NULL) {
        print_usage(stderr);
        fatal_error("no grammar file specified");
    }

    grammar_filename = grammar;
    grammar_input = fopen(grammar, "r");
    if (grammar_input == NULL)
        fatal_error("cannot open grammar file '%s': %s", grammar, strerror(errno));

    prologue_temp_file = tmpfile();
    if (prologue_temp_file == NULL)
        fatal_error("cannot create temporary prologue file: %s", strerror(errno));

    output_prefix = prefix;
    verbose_output = verbose;
    header_output = write_header;
}

/* Check final writes and close each output stream exactly once. */
static void
finish_generator(void)
{
    FILE *stream;

    stream = parser_output; parser_output = NULL;
    if (stream != NULL && fclose(stream) != 0)
        fatal_error("error while writing generated parser source");

    stream = header_output_stream; header_output_stream = NULL;
    if (stream != NULL && fclose(stream) != 0)
        fatal_error("error while writing generated header");

    stream = report_output; report_output = NULL;
    if (stream != NULL && fclose(stream) != 0)
        fatal_error("error while writing parser report");

    stream = grammar_input; grammar_input = NULL;
    if (stream != NULL && fclose(stream) != 0)
        fatal_error("error while closing grammar input");

    stream = prologue_temp_file; prologue_temp_file = NULL;
    if (stream != NULL && fclose(stream) != 0)
        fatal_error("error while closing temporary prologue file");
}

/* Release all allocations after the generated files have been closed. */
static void
cleanup_generator(void)
{
    int index;

    for (index = 0; index < state_count; index++) {
        if (states[index] != NULL) {
            free(states[index]->transitions);
            free(states[index]);
        }
    }
    free(states);
    states = NULL;

    for (index = 0; index < state_count; index++)
        free(action_rows[index].entries);
    free(action_rows);
    action_rows = NULL;

    for (index = 0; index < symbol_count - MAX_TERMINALS; index++)
        free(goto_rows[index].entries);
    free(goto_rows);
    goto_rows = NULL;

    for (index = 0; index < production_count; index++) {
        if (productions[index].semantic_action != NULL && productions[index].semantic_action != accept_action)
            free((void *)productions[index].semantic_action);
        free(productions[index].midrule_rhs);
    }

    free(packed_action_values);
    free(packed_check_values);
    free(action_displacements);
    free(goto_displacements);
    free(union_definition);
    packed_action_values = NULL;
    packed_check_values = NULL;
    action_displacements = NULL;
    goto_displacements = NULL;
    union_definition = NULL;
}

/* Run the complete grammar-to-parser generation pipeline. */
int
main(int argc, char **argv)
{
    initialize_generator(argc, argv);
    parse_declarations();
    parse_productions();
    compute_grammar_sets();
    build_lalr_states();
    build_parse_tables();
    pack_parse_tables();
    validate_all_token_names();

    /* No destination is truncated until grammar, tables and C names are valid. */
    if (verbose_output) {
        report_output = open_output_file(output_prefix, ".output");
        emit_state_report();
    }
    parser_output = open_output_file(output_prefix, ".tab.c");
    if (header_output)
        header_output_stream = open_output_file(output_prefix, ".tab.h");

    emit_parser_tables();
    emit_parser_runtime();

    if (shift_reduce_conflicts != 0)
        fprintf(stderr, "%d shift/reduce conflict(s)\n", shift_reduce_conflicts);
    if (reduce_reduce_conflicts != 0)
        fprintf(stderr, "%d reduce/reduce conflict(s)\n", reduce_reduce_conflicts);

    finish_generator();
    cleanup_generator();
    return EXIT_SUCCESS;
}

/* -------------------------------------------------------------------------
 * Generated parser runtime templates
 * -------------------------------------------------------------------------
 * The strings below are copied into the generated .tab.c file. Keeping
 * this runtime in one place makes the parser skeleton easy to audit and
 * avoids requiring a separate runtime library. The emitted code uses normal
 * C declarations and statements; token constants are emitted as an enum.
 */

static const char *accept_action = "\t\tyyval = ps[1].val; return 0;";

static const char *runtime_prefix_lines[256] = {
    "\n",
    "YYSTYPE yylval;\n",
    "static int yytranslate(int external_token)\n",
    "{\n",
    "\tint token;\n",
    "\tif (external_token < 0 ||\n",
    "\t    external_token >= (int)(sizeof yytrns / sizeof yytrns[0]))\n",
    "\t\treturn yyntoks;\n",
    "\ttoken = yytrns[external_token];\n",
    "\tif (token < 0 || token >= yyntoks)\n",
    "\t\treturn yyntoks;\n",
    "\treturn token;\n",
    "}\n",
    "void yyerror(const char *);\n",
    "int yyparse(void);\n",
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
    "		if (tk >= 0 && tk < yyntoks && yykw[tk] && !slax_pending) {\n",
    "			int _ii;\n",
    "			for (_ii = 0; _ii < yyidtokn; _ii++) {\n",
    "				int _idt = yyidtoks[_ii];\n",
    "				int _idn = yyadsp[s] + _idt;\n",
    "				if (_idn >= 0 && _idn < ActSz && yychk[_idn] == _idt) {\n",
    "					slax_ps_off = (int)(ps - stk);\n",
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
    "	if (yyr1[r] > 0)\n",
    "		yyval = ps[1].val;\n",
    "	else\n",
    "		yyval = (YYSTYPE){0};\n",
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

static const char *runtime_suffix_lines[32] = {
    "	}\n",
    "	goto stack;\n",
    "}\n",
    0
};
