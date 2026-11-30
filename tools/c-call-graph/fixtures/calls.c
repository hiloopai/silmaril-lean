#include "calls.h"
#define TWICE(f, x) ((f)(x) + (f)(x))
typedef int (*callback)(int);
extern int external(int) __asm__("external_link_name");
static int leaf(int x);
static int entry(int x);

struct methods {
    callback invoke;
};

static int leaf(int x) {
    return x == 0 ? 0 : entry(x - 1);
}

static callback factory(void) {
    return leaf;
}

static int accepting_callback(callback f, int x) {
    return f(x);
}

static int entry(int x) {
    static int counter;
    struct methods methods = {leaf};
    counter += 1;
    return TWICE(leaf, x) + (*(&leaf))(x) + accepting_callback(leaf, x)
           + factory()(x) + methods.invoke(x) + (x ? leaf : external)(x)
           + ((callback)leaf)(x) + external(x) + header_step(x)
           + sizeof(leaf(x));
}

int fixture(int x) {
#ifdef FEATURE
    return entry(x) + (x ? leaf(x) : header_step(x));
#else
    return entry(x);
#endif
}
