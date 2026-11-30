#include <errno.h>
#include <limits.h>
#include <stddef.h>
#include <stdio.h>
#include <stdlib.h>

#include "source.c"

#if !defined(__x86_64__) || !defined(__LP64__)
#error "The reference run requires x86-64 LP64"
#endif

_Static_assert(CHAR_BIT == 8 && UCHAR_MAX == 255, "unsigned char must be eight bits");
_Static_assert(sizeof(short) == 2 && sizeof(int) == 4, "unexpected short or int width");
_Static_assert(INT_MIN == -2147483647 - 1 && INT_MAX == 2147483647, "expected signed 32-bit int");
_Static_assert(sizeof(long) == 8 && sizeof(void *) == 8 && sizeof(size_t) == 8,
               "expected LP64 widths");
_Static_assert(sizeof(struct Pair) == 8 && _Alignof(struct Pair) == 4, "unexpected Pair layout");
_Static_assert(offsetof(struct Pair, sentinel) == 0 && offsetof(struct Pair, value) == 4,
               "unexpected Pair offsets");

int main(int argc, char **argv) {
    for (int i = 1; i < argc; ++i) {
        char *end;
        errno = 0;
        long input = strtol(argv[i], &end, 10);
        if (errno || end == argv[i] || *end || input < INT_MIN || input > INT_MAX) {
            fprintf(stderr, "invalid int input: %s\n", argv[i]);
            return 2;
        }
        struct Pair object = {.sentinel = 91, .value = (int)input};
        printf("%d\t%d\n", object.value, f(&object));
    }
    return 0;
}
