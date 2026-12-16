/* Independent x86-64 LP64 layout probe for examples/dwarf/Types.lean. */
struct Node {
    unsigned kind : 3;
    unsigned flags : 5;
    struct Node *next;
};

_Static_assert(sizeof(unsigned) == 4, "unsigned");
_Static_assert(sizeof(struct Node *) == 8, "pointer");
_Static_assert(sizeof(struct Node) == 16, "record");
_Static_assert(__builtin_offsetof(struct Node, next) == 8, "next");

int main(void) {
    for (unsigned i = 0; i < 256; ++i) {
        struct Node v = { i & 7, i >> 3, 0 };
        if (*(const unsigned char *)&v != i)
            return 1;
    }
    return 0;
}
