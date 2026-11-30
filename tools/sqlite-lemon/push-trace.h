/* Observation macros shared by two single-threaded harnesses. */
#include <stdlib.h>
#include <stdio.h>

static int push_trace_enabled, push_trace_depth;
#define PUSH_TRACE(...) do { \
  if (push_trace_depth == 1) printf(__VA_ARGS__); \
} while (0)

#define PUSH_TRACE_REDUCE(rule, major, minor) do { \
  if (push_trace_depth == 1) { \
    printf("reduce %u %d ", (rule), (major)); \
    PUSH_TRACE_MINOR(minor); \
    putchar('\n'); \
  } \
} while (0)

/* Nested SQLite parses run normally while the outer C action is in progress.
   Observe only the outer object, with its initial stack still in use. */
#define PUSH_TRACE_BEGIN(parser, major, minor) do { \
  if (push_trace_enabled && ++push_trace_depth == 1) { \
    if ((parser)->yystackEnd != (parser)->yystk0 + YYSTACKDEPTH - 1) abort(); \
    printf("push %d ", (major)); \
    PUSH_TRACE_MINOR(minor); \
    putchar('\n'); \
  } \
} while (0)

#define PUSH_TRACE_END(parser) do { \
  if (push_trace_enabled && push_trace_depth-- == 1) { \
    if ((parser)->yystackEnd != (parser)->yystk0 + YYSTACKDEPTH - 1) abort(); \
    const yyStackEntry *entry = (parser)->yytos; \
    printf("end"); \
    for (; entry > (parser)->yystack; --entry) \
      printf(" %d:%d", (int)entry->major, (int)entry->stateno); \
    putchar('\n'); \
  } \
} while (0)
