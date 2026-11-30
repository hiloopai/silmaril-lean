%name Demo
%token_prefix TK_
%token_type {int}
%include {
#include <assert.h>
#include <stdlib.h>
static int result;
}
%syntax_error { (void)yymajor; (void)TOKEN; result = -1; }
%parse_accept { result = 1; }

%token UNKNOWN.
%fallback ID BEGIN OTHER.
%wildcard ANY.
%token_class ids ID|STRING.
input ::= stmt.
stmt ::= BEGIN X.
stmt ::= ids Y.
stmt ::= ANY Z.

%code {
static void expect(int first, int second, int outcome){
  void *parser = DemoAlloc(malloc);
  result = 0;
  Demo(parser, first, 0);
  Demo(parser, second, 0);
  if( !result ) Demo(parser, 0, 0);
  assert( result == outcome );
  DemoFree(parser, free);
}
int main(void){
  expect(TK_BEGIN, TK_Y, -1);   /* direct BEGIN wins over fallback ID */
  expect(TK_BEGIN, TK_X, 1);
  expect(TK_OTHER, TK_Y, 1);    /* fallback ID wins over wildcard ANY */
  expect(TK_OTHER, TK_Z, -1);
  expect(TK_UNKNOWN, TK_Z, 1);  /* wildcard on a miss with no fallback */
  return 0;
}
}
