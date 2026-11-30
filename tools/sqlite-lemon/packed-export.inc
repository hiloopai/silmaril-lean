/* Compiled after tables and lookup functions copied verbatim from the
** emitted parser. The trace pointers stay null and assertions stay active. */
#define COUNT(array) ((int)(sizeof(array)/sizeof((array)[0])))
#define DUMP(label, array) do {                        \
  int j;                                               \
  printf("%s", (label));                               \
  for(j=0; j<COUNT(array); j++) {                       \
    printf(" %d", (int)(array)[j]);                     \
  }                                                    \
  putchar('\n');                                       \
} while(0)

int main(void){
  int state, symbol, rule;
#ifdef YYERRORSYMBOL
#error "The checked profile excludes the error-recovery symbol"
#endif
  printf("bounds %d %d %d %d %d %d %d %d %d %d %d %d\n",
         YYNSTATE, YYNTOKEN, YYNRULE, YY_MAX_SHIFT, YY_MIN_SHIFTREDUCE,
         YY_MAX_SHIFTREDUCE, YY_ERROR_ACTION, YY_ACCEPT_ACTION,
         YY_NO_ACTION, YY_MIN_REDUCE, YY_MAX_REDUCE, YYNOCODE);
  DUMP("actions", yy_action);
  DUMP("tags", yy_lookahead);
  DUMP("shifts", yy_shift_ofst);
  DUMP("gotos", yy_reduce_ofst);
  DUMP("defaults", yy_default);
  DUMP("rule-lhs", yyRuleInfoLhs);
  DUMP("rule-rhs", yyRuleInfoNRhs);
  printf("fallback-codes");
  for(symbol=0; symbol<YYNTOKEN; symbol++){
#ifdef YYFALLBACK
    printf(" %d", (int)yyFallback[symbol]);
#else
    printf(" 0");
#endif
  }
  putchar('\n');
#ifdef YYWILDCARD
  printf("wildcard-code %d\n", YYWILDCARD);
#else
  printf("wildcard-code 0\n");
#endif
  for(state=0; state<YYNSTATE; state++){
    printf("terminal-actions");
    for(symbol=0; symbol<YYNTOKEN; symbol++){
      printf(" %d", (int)yy_find_shift_action((YYCODETYPE)symbol, (YYACTIONTYPE)state));
    }
    putchar('\n');
    printf("goto-actions");
    for(symbol=YYNTOKEN; symbol<YYNOCODE; symbol++){
      int index = state<=YY_REDUCE_COUNT ? yy_reduce_ofst[state]+symbol : -1;
      /* With no error symbol, the template asserts that this cell exists. */
      int hit = index>=0 && index<YY_ACTTAB_COUNT && yy_lookahead[index]==symbol;
      int action = hit ? yy_find_reduce_action((YYACTIONTYPE)state, (YYCODETYPE)symbol) : -1;
      printf(" %d", action);
    }
    putchar('\n');
  }
  printf("pending-actions");
  for(rule=YY_MIN_REDUCE; rule<=YY_MAX_REDUCE; rule++){
    printf(" %d", (int)yy_find_shift_action(0, (YYACTIONTYPE)rule));
  }
  putchar('\n');
  return ferror(stdout)!=0;
}
