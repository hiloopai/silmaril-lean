/* The public SQL checks use sqlite3_bind_* and sqlite3_column_* below this
 * shared-library boundary. This wrapper also observes the internal decimal
 * scanner before millisecond quantization would hide a bit difference. */
#include "sqlite3.c"

int silmaril_datetime_atof(const char *text, uint64_t *bits) {
  double result;
  if (sqlite3AtoF(text, &result) <= 0) return 0;
  memcpy(bits, &result, sizeof(result));
  return 1;
}
