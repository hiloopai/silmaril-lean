struct Pair {
    int sentinel;
    int value;
};

int f(struct Pair *p) {
    return (int)(unsigned char)p->value;
}
