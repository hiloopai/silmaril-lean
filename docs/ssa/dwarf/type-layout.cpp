// Compile the object with debug information and the probe without it.
#ifdef OVERALIGNED
#define RECORD_ALIGN alignas(16)
#define FIELD_ALIGN alignas(8)
#else
#define RECORD_ALIGN
#define FIELD_ALIGN
#endif

struct A { unsigned first; };
struct B { unsigned second; };
struct RECORD_ALIGN Derived : A, protected B {
  unsigned x : 3;
  unsigned y : 5;
  FIELD_ALIGN unsigned z;
  unsigned values[3];
};

#ifndef PROBE
Derived object;
#else
#include <limits.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

extern Derived object;
static_assert(CHAR_BIT == 8 && sizeof(unsigned) == 4 && sizeof(size_t) == 8, "LP64 fixture");

static void fact(size_t n) { printf("%zu\n", n); }

template <class T> static void layout() {
  fact(sizeof(T));
  fact(alignof(T));
}

static size_t offset(const void *p, const void *origin = &object) {
  return reinterpret_cast<uintptr_t>(p) - reinterpret_cast<uintptr_t>(origin);
}

// Measure the complete low-bit-first range set by one field assignment.
static void bits() {
  unsigned char bytes[sizeof(object)];
  memcpy(bytes, &object, sizeof(bytes));
  size_t start = 0, width = 0;
  for (size_t i = 0; i < 8 * sizeof(bytes); ++i) {
    if ((bytes[i / 8] >> (i % 8)) & 1u) {
      if (!width) start = i;
      if (i != start + width) abort();
      ++width;
    }
  }
  if (!width) abort();
  fact(start);
  fact(width);
}

int main() {
  layout<unsigned>();
  layout<size_t>();
  layout<A>();
  layout<B>();
  layout<decltype(object.values)>();
  layout<Derived>();
  const A *a = &object;
  // Explicit C-style conversion to an inaccessible unambiguous base.
  const B *b = (const B *)&object;
  fact(offset(a));
  fact(offset(b));
  fact(offset(&a->first, a));
  fact(offset(&b->second, b));
  fact(offset(&object.z));
  fact(__alignof__(object.z));
  fact(offset(&object.values));
  fact(offset(&object.values[2]));
  volatile unsigned ones = ~0u;
  memset(&object, 0, sizeof(object));
  object.x = ones;
  bits();
  memset(&object, 0, sizeof(object));
  object.y = ones;
  bits();
}
#endif
