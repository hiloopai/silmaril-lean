struct slab {
  signed char prefix;
  int value;
  signed char tail;
};

int read_value(struct slab *p) {
  return (int)(unsigned char)p->value;
}
