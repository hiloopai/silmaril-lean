/* Native LP64 observations corresponding to SysV.Examples.Thms.
   Build without optimization so that the full va_list is materialized. */
#include <assert.h>
#include <stdarg.h>
#include <stddef.h>
#include <stdint.h>
#include <string.h>

struct mixed { double d; int i; };
struct big { long a, b, c; };
struct bits { unsigned i : 3; signed j : 5; unsigned long : 0; char c; };
struct __attribute__((packed)) packed_bits { unsigned long i : 62; signed j : 4; };
struct cursor { unsigned gp, fp; void *overflow, *save; };

_Static_assert(sizeof(void *) == 8 && sizeof(long) == 8, "LP64");
_Static_assert(sizeof(va_list) == 24 && sizeof(struct cursor) == 24, "va_list");
_Static_assert(sizeof(struct bits) == 12 && offsetof(struct bits, c) == 8, "barrier");
_Static_assert(sizeof(struct packed_bits) == 9, "crossing bit-field");

static struct cursor inspect(va_list ap, unsigned gp, unsigned fp) {
    struct cursor c;
    memcpy(&c, ap, sizeof c);
    assert(c.gp == gp && c.fp == fp);
    return c;
}

static void check_mixed(int named, ...) {
    va_list ap, copy;
    va_start(ap, named);
    va_copy(copy, ap);
    struct cursor c = inspect(ap, 8, 48);
    struct mixed m = va_arg(ap, struct mixed);
    assert(m.d == 2.0 && m.i == 37);
    assert(inspect(ap, 16, 64).overflow == c.overflow);
    inspect(copy, 8, 48);
    assert(va_arg(copy, struct mixed).i == 37);
    va_end(copy);
    va_end(ap);
}

/* The result pointer occupies RDI, so f spills. The mixed spill must
   leave XMM0 available to the subsequent double. */
static struct big check_hidden(long a, long b, long c, long d, long e, long f, ...) {
    va_list ap;
    va_start(ap, f);
    uintptr_t overflow = (uintptr_t)inspect(ap, 48, 48).overflow;
    assert(overflow % 16 == 8);
    struct mixed m = va_arg(ap, struct mixed);
    assert(m.i == 37 && m.d == 2.0);
    assert((uintptr_t)inspect(ap, 48, 48).overflow == overflow + 16);
    assert(va_arg(ap, double) == 7.0);
    inspect(ap, 48, 64);
    va_end(ap);
    return (struct big){a + b, c + d, e + f};
}

static void check_fp(int named, ...) {
    va_list ap;
    va_start(ap, named);
    for (int i = 0; i < 8; ++i) {
        assert(va_arg(ap, double) == i);
    }
    uintptr_t overflow = (uintptr_t)inspect(ap, 8, 176).overflow;
    assert(va_arg(ap, struct mixed).i == 37);
    assert((uintptr_t)inspect(ap, 8, 176).overflow == overflow + 16);
    assert(va_arg(ap, int) == 9);
    inspect(ap, 16, 176);
    va_end(ap);
}

#ifdef __AVX512F__
typedef float v32 __attribute__((vector_size(32)));
typedef float v64 __attribute__((vector_size(64)));

static void check_wide(int a, double d, v32 u, v64 v, ...) {
    assert(a == 1 && d == 2 && u[0] == 3 && v[0] == 4);
    va_list ap;
    va_start(ap, v);
    uintptr_t base = (uintptr_t)inspect(ap, 8, 96).overflow;
    assert(base % 64 == 0);
    assert(va_arg(ap, int) == 5);
    assert(va_arg(ap, long double) == 6);
    assert((uintptr_t)inspect(ap, 16, 96).overflow == base + 16);
    assert(va_arg(ap, v32)[0] == 7);
    assert((uintptr_t)inspect(ap, 16, 96).overflow == base + 64);
    assert(va_arg(ap, v64)[0] == 8);
    assert((uintptr_t)inspect(ap, 16, 96).overflow == base + 128);
    assert(va_arg(ap, double) == 9);
    inspect(ap, 16, 112);
    va_end(ap);
}
#endif

int main(void) {
    struct mixed m = {2.0, 37};
    check_mixed(1, m);
    struct big r = check_hidden(1, 2, 3, 4, 5, 6, m, 7.0);
    assert(r.a == 3 && r.b == 7 && r.c == 11);
    check_fp(0, 0., 1., 2., 3., 4., 5., 6., 7., m, (short)9);
#ifdef __AVX512F__
    check_wide(1, 2., (v32){3}, (v64){4}, 5, 6.L, (v32){7}, (v64){8}, 9.f);
#endif
    return 0;
}
