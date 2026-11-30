struct slab {
  signed char prefix;
  int value;
  signed char tail;
};

unsigned long slab_size(void) {
  return sizeof(struct slab);
}
