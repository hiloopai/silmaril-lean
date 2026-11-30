%name PushDemo
%token_prefix TK_
%token_type {int}
%extra_context {int context}
%extra_argument {int extra}
%stack_size 4
%include {
#include <assert.h>
#include <stdlib.h>
#include "push-trace.h"
#define YYNOERRORRECOVERY 1
#define PUSH_TRACE_MINOR(minor) printf("%d", (minor))
}
%syntax_error {
  PUSH_TRACE("effect error %d:%d:%d:%d\n", context, extra, yymajor, TOKEN);
}
%stack_overflow {
  PUSH_TRACE("effect overflow %d:%d\n", context, extra);
}
%token_destructor {
  PUSH_TRACE("effect destroy %d:%d\n", (int)yymajor, $$);
}
%token UNKNOWN BAD.
%fallback ID BEGIN OTHER.
%wildcard ANY.
%token_class ids ID|STRING.

input ::= stmt.
stmt ::= BEGIN atom END.
stmt ::= ids(A) Y. {
  PUSH_TRACE("effect alias %d:%d:%d:%d:%d:%d\n", context, extra, @A, A, yyLookahead, yyLookaheadToken);
}
stmt ::= ANY(A) Z. {
  PUSH_TRACE("effect alias %d:%d:%d:%d:%d:%d\n", context, extra, @A, A, yyLookahead, yyLookaheadToken);
}
atom ::= prefix.
prefix ::= X.
stmt ::= GOTO atom2 END.
atom2 ::= prefix2. { (void)context; }
prefix2 ::= Q.
stmt ::= NEST seq.
seq ::= OPEN seq CLOSE.
seq ::= .

%code {
static void *start(const char *label){
  printf("case %s %d\n", label, YYSTACKDEPTH);
  return PushDemoAlloc(malloc, 71);
}
static void feed(void *parser, int major, int minor){
  PushDemo(parser, major, minor, 200 + minor);
}
static unsigned allocations;
static unsigned releases;

static void *failedAlloc(size_t bytes){
  assert(bytes == sizeof(yyParser));
  ++allocations;
  return NULL;
}

static void *checkedAlloc(size_t bytes){
  assert(bytes == sizeof(yyParser));
  ++allocations;
  return malloc(bytes);
}

static void checkedFree(void *p){
  assert(p);
  ++releases;
  free(p);
}

static void checkStorage(void){
  struct {
    yyParser parser;
    unsigned char suffix[2];
  } caller = { .suffix = { 0xa5, 0x5a } };
  assert(!YYDYNSTACK && YYSTACKDEPTH == 4);
  assert(PushDemoAlloc(failedAlloc, 71) == NULL && allocations == 1);
  PushDemoFree(NULL, checkedFree);
  assert(releases == 0);
  yyParser *allocated = PushDemoAlloc(checkedAlloc, 71);
  assert(allocated && allocated->yytos == allocated->yystk0 && allocations == 2);
  PushDemoFree(allocated, checkedFree);
  assert(releases == 1);
  for (int i = 0; i < 2; ++i) {
    PushDemoInit(&caller.parser, 71);
    assert(caller.parser.context == 71 && caller.parser.yytos == caller.parser.yystk0
           && caller.parser.yystack == caller.parser.yystk0
           && caller.parser.yystackEnd == &caller.parser.yystk0[3]
           && caller.parser.yytos->stateno == 0 && caller.parser.yytos->major == 0);
    feed(&caller.parser, TK_BEGIN, 1);
    PushDemoFinalize(&caller.parser);
    assert(caller.suffix[0] == 0xa5 && caller.suffix[1] == 0x5a && releases == 1);
  }
}

int main(void){
  void *parser;
  checkStorage();
  push_trace_enabled = 1;
  parser = start("reuse-and-direct");
  feed(parser, TK_BEGIN, 10);
  feed(parser, TK_BAD, 11);
  feed(parser, TK_X, 12);
  feed(parser, TK_END, 13);
  feed(parser, 0, 14);
  feed(parser, TK_OTHER, 15);
  feed(parser, TK_Y, 16);
  feed(parser, 0, 17);
  PushDemoFree(parser, free);
  parser = start("goto-pending");
  feed(parser, TK_GOTO, 18);
  feed(parser, TK_Q, 19);
  feed(parser, TK_END, 20);
  feed(parser, 0, 21);
  PushDemoFree(parser, free);
  parser = start("wildcard");
  feed(parser, TK_UNKNOWN, 21);
  feed(parser, TK_Z, 22);
  feed(parser, 0, 23);
  PushDemoFree(parser, free);
  parser = start("shift-overflow");
  feed(parser, TK_NEST, 30);
  feed(parser, TK_OPEN, 31);
  feed(parser, TK_OPEN, 32);
  feed(parser, TK_OPEN, 33);
  PushDemoFree(parser, free);
  parser = start("epsilon-overflow");
  feed(parser, TK_NEST, 40);
  feed(parser, TK_OPEN, 41);
  feed(parser, TK_OPEN, 42);
  feed(parser, TK_CLOSE, 43);
  PushDemoFree(parser, free);
  parser = start("eof-error");
  feed(parser, TK_BEGIN, 50);
  feed(parser, 0, 51);
  PushDemoFree(parser, free);
}
}
