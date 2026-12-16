#define VALUE 4
#include "more.h"
#undef VALUE
#define VALUE 8
int main(void) { return PLUS(VALUE); }
