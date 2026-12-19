%{
long parse_result;
%}

%union {
    long integer;
}

%token <integer> NUMBER
%type <integer> input expression
%left '+'

/* The scanner is generated into the same .tab.c file as the parser. */
%scanner
[[:space:]]+ { }
[0-9]+ {
    yylval.integer = strtol(yytext, NULL, 10);
    return NUMBER;
}
[+] { return '+'; }
%endscanner

%%

input:
    expression { parse_result = $1; }
    ;

expression:
      NUMBER                  { $$ = $1; }
    | expression '+' NUMBER   { $$ = $1 + $3; }
    ;

%%

void
yyerror(const char *message)
{
    fprintf(stderr, "%s\n", message);
}

int
main(void)
{
    if (yyparse() != 0)
        return 1;

    printf("%ld\n", parse_result);
    return 0;
}
