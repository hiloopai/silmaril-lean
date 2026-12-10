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

struct fields { float a; int b; long c; };
union U { long double ld; struct fields f; };
union reversed { struct fields f; long double ld; };
struct __attribute__((packed)) P { char c; int i; };
struct R { char pad[3]; struct P p; };
_Static_assert(sizeof(union U) == 16 && _Alignof(union U) == 16, "union of record");
_Static_assert(sizeof(struct P) == 5 && sizeof(struct R) == 8, "packed member");
_Static_assert(offsetof(struct R, p) + offsetof(struct P, i) == 4, "realigned int");

static long take_u(union U u, int following) {
    return (long)u.f.a + u.f.b + u.f.c + following;
}

static union U make(int x) {
    return (union U){.f = {(float)x, x + 1, x + 2}};
}

static struct R echo_r(struct R r) {
    return r;
}

static union U check_record(int named, ...) {
    va_list ap;
    va_start(ap, named);
    void *overflow = inspect(ap, 8, 48).overflow;
    union U u = va_arg(ap, union U);
    assert(u.f.a == 1 && u.f.b == 2 && u.f.c == 3);
    assert(inspect(ap, 24, 48).overflow == overflow);
    assert(va_arg(ap, long) == 123);
    assert(inspect(ap, 32, 48).overflow == overflow);
    union reversed v = va_arg(ap, union reversed);
    assert(v.f.a == 4 && v.f.b == 5 && v.f.c == 6);
    assert(inspect(ap, 48, 48).overflow == overflow);
    va_end(ap);
    return u;
}

static union reversed flip(union U u) {
    return (union reversed){.f = u.f};
}

/* The inner P by itself spills. In R its int is aligned and R fits
   in one GP register, leaving the next slot available. */
static struct R check_realigned(int named, ...) {
    va_list ap;
    va_start(ap, named);
    uintptr_t base = (uintptr_t)inspect(ap, 8, 48).overflow;
    struct P p = va_arg(ap, struct P);
    assert(p.c == 'a' && p.i == 12);
    assert((uintptr_t)inspect(ap, 8, 48).overflow == base + 8);
    struct R r = va_arg(ap, struct R);
    assert(r.pad[0] == 'b' && r.p.c == 'c' && r.p.i == 34);
    assert((uintptr_t)inspect(ap, 16, 48).overflow == base + 8);
    assert(va_arg(ap, long) == 56);
    inspect(ap, 24, 48);
    va_end(ap);
    return r;
}

/* GNU packed outer record with a naturally aligned bit-field child. */
struct bit_p { unsigned i : 1; };
struct __attribute__((packed)) bit_r { char c; struct bit_p p; };
_Static_assert(sizeof(struct bit_p) == 4 && _Alignof(struct bit_p) == 4, "bit-field unit");
_Static_assert(sizeof(struct bit_r) == 5 && _Alignof(struct bit_r) == 1, "packed parent");
_Static_assert(offsetof(struct bit_r, p) == 1, "displaced child");

static int get_bit(struct bit_r r, int next) {
    return r.c + r.p.i + next;
}

static struct bit_r make_bit(int x) {
    return (struct bit_r){(char)x, {1}};
}

static void check_bit(int named, ...) {
    va_list ap;
    va_start(ap, named);
    void *overflow = inspect(ap, 8, 48).overflow;
    struct bit_r r = va_arg(ap, struct bit_r);
    assert(r.c == 12 && r.p.i == 1);
    assert(inspect(ap, 16, 48).overflow == overflow);
    assert(va_arg(ap, int) == 7);
    assert(inspect(ap, 24, 48).overflow == overflow);
    va_end(ap);
}

/* Merge the inner union before combining it with the long double.
   Flattening merges X87 with SSE before seeing INTEGER. */
union nested {
    long double ld;
    union { double d; long words[2]; } inner;
};
struct shifted { float prefix; struct { int i; float f; } child; };
_Static_assert(sizeof(union nested) == 16 && _Alignof(union nested) == 16, "nested union");
_Static_assert(offsetof(struct shifted, child) == 4, "partial initial eightbyte");

static union nested check_nested(union nested named, ...) {
    assert(named.inner.words[0] == 11 && named.inner.words[1] == 22);
    va_list ap;
    va_start(ap, named);
    void *overflow = inspect(ap, 16, 48).overflow;
    union nested n = va_arg(ap, union nested);
    assert(n.inner.words[0] == 33 && n.inner.words[1] == 44);
    assert(inspect(ap, 32, 48).overflow == overflow);
    assert(va_arg(ap, long) == 55);
    assert(va_arg(ap, double) == 6.0);
    assert(inspect(ap, 40, 64).overflow == overflow);
    struct shifted s = va_arg(ap, struct shifted);
    assert(s.prefix == 1 && s.child.i == 2 && s.child.f == 3);
    assert(inspect(ap, 48, 80).overflow == overflow);
    va_end(ap);
    return n;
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
    struct bit_r bits = make_bit(12);
    assert(get_bit(bits, 7) == 20);
    check_bit(0, bits, 7);
    union U u = make(1);
    assert(take_u(u, 7) == 13);
    union reversed v = {.f = {4, 5, 6}};
    union reversed reversed = flip(check_record(0, u, 123L, v));
    assert(reversed.f.a == 1 && reversed.f.b == 2 && reversed.f.c == 3);
    struct R realigned = check_realigned(0, (struct P){'a', 12}, (struct R){{'b'}, {'c', 34}}, 56L);
    assert(echo_r(realigned).p.i == 34);
    union nested first = {.inner.words = {11, 22}}, second = {.inner.words = {33, 44}};
    struct shifted s = {1, {2, 3}};
    union nested got = check_nested(first, second, 55L, 6., s);
    assert(got.inner.words[0] == 33 && got.inner.words[1] == 44);
    check_mixed(1, m);
    struct big r = check_hidden(1, 2, 3, 4, 5, 6, m, 7.0);
    assert(r.a == 3 && r.b == 7 && r.c == 11);
    check_fp(0, 0., 1., 2., 3., 4., 5., 6., 7., m, (short)9);
#ifdef __AVX512F__
    check_wide(1, 2., (v32){3}, (v64){4}, 5, 6.L, (v32){7}, (v64){8}, 9.f);
#endif
    return 0;
}
