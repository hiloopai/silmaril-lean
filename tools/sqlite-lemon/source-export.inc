/* Called for -g before parser construction, after Lemon has read the source.
** The declaration hooks in check.sh report fallback and precedence in
** declaration order and record the byte offsets of terminating rule dots. */
static int source_probe;
static const char *source_input;

static void source_priority(const struct symbol *symbol){
  const char *assoc = symbol->assoc==LEFT ? "left" :
                      symbol->assoc==RIGHT ? "right" : "nonassoc";
  printf("priority %s %d %s\n", symbol->name, symbol->prec, assoc);
}

static void source_dump(struct lemon *lemon){
  const struct rule *rule;
  int i;
  FindRulePrecedences(lemon);
  printf("start %s\n", lemon->start ? lemon->start : lemon->startRule->lhs->name);
  printf("wildcard %s\n", lemon->wildcard ? lemon->wildcard->name : "-");
  for(i=1; i<lemon->nterminal; i++){
    printf("terminal %s\n", lemon->symbols[i]->name);
  }
  for(rule=lemon->rule; rule; rule=rule->next){
    printf("source-rule %d %s %s %d", rule->index, rule->lhs->name,
           rule->precsym ? rule->precsym->name : "-", rule->code!=0);
    for(i=0; i<rule->nrhs; i++){
      printf(" ");
      logical_slot(rule->rhs[i]);
    }
    printf("\n");
  }
}
