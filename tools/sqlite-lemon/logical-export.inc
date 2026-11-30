/* Included by the differential check in the hash-verified Lemon source.
** Export names and source-order rule indices, using a sorted LR(0) kernel
** as each state's name. The hook in buildshifts records whole-slot edges
** before they are flattened into one action per terminal. */

static void logical_kernel(const struct state *state){
  const struct config *item;
  const char *sep = "";
  for(item = state->bp; item; item = item->bp){
    printf("%s%d.%d", sep, item->rp->index, item->dot);
    sep = ",";
  }
}

static void logical_slot(const struct symbol *symbol){
  int i;
  if( symbol->type==MULTITERMINAL ){
    printf("M:");
    for(i=0; i<symbol->nsubsym; i++){
      printf("%s%s", i ? "," : "", symbol->subsym[i]->name);
    }
  }else{
    printf("%c:%s", symbol->type==TERMINAL ? 'T' : 'N', symbol->name);
  }
}

static void logical_edge(const struct state *from, const struct symbol *label,
                         const struct state *to){
  printf("goto ");
  logical_kernel(from);
  printf(" ");
  logical_slot(label);
  printf(" ");
  logical_kernel(to);
  printf("\n");
}

static void logical_dump(const struct lemon *lemon){
  const struct rule *rule;
  int i, j;
  printf("start %s\n", lemon->start ? lemon->start : lemon->startRule->lhs->name);
  printf("conflicts %d\n", lemon->nconflict);
  printf("wildcard %s\n", lemon->wildcard ? lemon->wildcard->name : "-");
  for(i=1; i<lemon->nterminal; i++){
    const struct symbol *symbol = lemon->symbols[i];
    printf("terminal %s\n", symbol->name);
    if( symbol->fallback ){
      printf("fallback %s %s\n", symbol->name, symbol->fallback->name);
    }
    if( symbol->prec>=0 ){
      const char *assoc = symbol->assoc==LEFT ? "left" :
                          symbol->assoc==RIGHT ? "right" : "nonassoc";
      printf("priority %s %d %s\n", symbol->name, symbol->prec, assoc);
    }
  }
  for(rule=lemon->rule; rule; rule=rule->next){
    printf("rule %d %s %s", rule->index, rule->lhs->name,
           rule->precsym ? rule->precsym->name : "-");
    for(j=0; j<rule->nrhs; j++){
      printf(" ");
      logical_slot(rule->rhs[j]);
    }
    printf("\n");
  }
  for(i=0; i<lemon->nstate; i++){
    const struct state *state = lemon->sorted[i];
    const struct config *item;
    const struct action *action;
    const struct symbol *lastKey = 0;
    int ordinal = 0;
    printf("state ");
    logical_kernel(state);
    printf("\n");
    if( i==0 ){
      printf("initial ");
      logical_kernel(state);
      printf("\n");
    }
    for(item=state->cfp; item; item=item->next){
      printf("item ");
      logical_kernel(state);
      printf(" %d.%d\n", item->rp->index, item->dot);
      for(j=0; j<lemon->nterminal; j++){
        if( SetFind(item->fws, j) ){
          printf("lookahead ");
          logical_kernel(state);
          printf(" %d.%d %s\n", item->rp->index, item->dot, lemon->symbols[j]->name);
        }
      }
    }
    for(action=state->ap; action; action=action->next){
      switch( action->type ){
        case SHIFT: case ACCEPT: case REDUCE: case ERROR: break;
        default: continue;
      }
      if( action->sp!=lastKey ){
        lastKey = action->sp;
        ordinal = 0;
      }
      printf("action ");
      logical_kernel(state);
      printf(" %c:%s %d ", action->sp->index<lemon->nterminal ? 'T' : 'N',
             action->sp->name, ordinal++);
      switch( action->type ){
        case SHIFT: printf("shift "); logical_kernel(action->x.stp); break;
        case REDUCE: printf("reduce %d", action->x.rp->index); break;
        case ERROR: printf("error"); break;
        case ACCEPT: printf("accept"); break;
        default: abort();
      }
      printf("\n");
    }
  }
}

/* Only identities are exported here. Decisions come from the generated C. */
static void packed_identities(const struct lemon *lemon){
  const struct rule *rule;
  int i;
  for(i=0; i<lemon->nsymbol; i++){
    const struct symbol *symbol = lemon->symbols[i];
    printf("symbol %c:%s\n", i<lemon->nterminal ? 'T' : 'N', symbol->name);
  }
  for(i=0; i<lemon->nxstate; i++){
    printf("runtime-state ");
    logical_kernel(lemon->sorted[i]);
    printf("\n");
  }
  for(rule=lemon->rule; rule; rule=rule->next){
    printf("runtime-rule %d %d\n", rule->iRule, rule->index);
  }
}
