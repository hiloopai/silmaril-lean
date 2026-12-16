extern long caller(long, long);

int main(void) {
    return caller(7, 11) != 56;
}
