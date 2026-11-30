/* Compile against the standalone parser rather than the amalgamation, which
 * elides Alloc and Free. Check the layouts used by the Linux x86-64 profile. */
#include <stddef.h>
#include "parse.c"

_Static_assert(YYSTACKDEPTH == 50 && YYDYNSTACK == 1, "SQLite inline stack profile");
_Static_assert(YYNOERRORRECOVERY == 1 && YYPARSEFREENEVERNULL == 1, "SQLite wrapper profile");

#if defined(__linux__) && defined(__x86_64__) && defined(__LP64__)
_Static_assert(sizeof(Token) == 16 && _Alignof(Token) == 8, "Token layout");
_Static_assert(offsetof(Token, z) == 0 && offsetof(Token, n) == 8
               && sizeof(((Token *)0)->n) == 4, "Token fields");
_Static_assert(sizeof(yyStackEntry) == 24 && _Alignof(yyStackEntry) == 8, "stack entry layout");
_Static_assert(offsetof(yyStackEntry, stateno) == 0 && sizeof(YYACTIONTYPE) == 2
               && offsetof(yyStackEntry, major) == 2 && sizeof(YYCODETYPE) == 2
               && offsetof(yyStackEntry, minor) == 8 && sizeof(YYMINORTYPE) == 16, "stack fields");
_Static_assert(sizeof(yyParser) == 1232 && _Alignof(yyParser) == 8, "parser object layout");
_Static_assert(offsetof(yyParser, yytos) == 0 && offsetof(yyParser, pParse) == 8
               && offsetof(yyParser, yystackEnd) == 16 && offsetof(yyParser, yystack) == 24
               && offsetof(yyParser, yystk0) == 32, "parser object fields");
#endif

_Static_assert(_Generic(&sqlite3ParserInit, void (*)(void *, Parse *): 1, default: 0), "Init signature");
_Static_assert(_Generic(&sqlite3ParserAlloc, void *(*)(void *(*)(u64), Parse *): 1, default: 0),
               "Alloc signature");
_Static_assert(_Generic(&sqlite3Parser, void (*)(void *, int, Token): 1, default: 0), "push signature");
_Static_assert(_Generic(&sqlite3ParserFinalize, void (*)(void *): 1, default: 0), "Finalize signature");
_Static_assert(_Generic(&sqlite3ParserFree, void (*)(void *, void (*)(void *)): 1, default: 0),
               "Free signature");
_Static_assert(_Generic(&sqlite3ParserFallback, int (*)(int): 1, default: 0), "Fallback signature");
