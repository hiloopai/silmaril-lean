%start_symbol input
%token_class keys KEY|WORD.
%fallback KEY FALL.
%wildcard ANY.
%token RESERVED.
%left PLUS MINUS.
%nonassoc LT.
%right HIGH POW.
input ::= X shared tail D.
input ::= Y shared tail E.
input ::= EXPR expr.
input ::= C eps keys.
input ::= W ANY.
shared ::= Z.
tail ::= .
eps ::= .
expr ::= expr PLUS expr. [HIGH]
expr ::= expr LT expr.
expr ::= NUM.
expr ::= expr MINUS expr.
expr ::= expr POW expr.
input ::= R low A.
input ::= R high A.
input ::= S low B.
low ::= K. [LT]
high ::= K. [HIGH]
input ::= MIX UNRANKED|LT|HIGH.
