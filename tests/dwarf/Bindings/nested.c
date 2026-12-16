static inline __attribute__((always_inline)) long leaf(long input) {
    {
        long local = input;
        long unused = __builtin_popcountl(input);
        __asm__ volatile("nop" : "+r"(local));
        return local * 3;
    }
}
static inline __attribute__((always_inline)) long mid(long x) {
    return leaf(x) + 1;
}
long caller(long a, long b) {
    long local = mid(a);
    return local + mid(b);
}
