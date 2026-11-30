struct slab {
  signed char prefix;
  int value;
  signed char tail;
};

unsigned long value_offset(void) {
  return offsetof(struct slab, value);
}
