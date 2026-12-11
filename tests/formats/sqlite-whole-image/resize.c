/* Disposable observation of the pinned library. Open the fixture read-only.
   Only during schema load, optionally fail the first chosen benign allocation.
   Run in a separate process for each observation. Never part of the checker. */
#include "sqlite3.h"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static sqlite3_mem_methods original;
static int benign, armed, target, denied;
static void begin(void) { benign++; }
static void end(void) { benign--; }
static void *allocate(int n) {
  if (armed && benign && target == n && !denied) {
    denied = 1;
    printf("ALLOC %d 0\n", n);
    return NULL;
  }
  void *p = original.xMalloc(n);
  if (armed && benign && (n == 240 || n == 288 || n == 1024))
    printf("ALLOC %d %d\n", n, p ? original.xSize(p) : 0);
  return p;
}
static void require(int rc) {
  if (rc != SQLITE_OK) {
    fprintf(stderr, "SQLite returned %d\n", rc);
    exit(1);
  }
}
static int output(void *ctx, int n, char **values, char **names) {
  (void)names;
  if (n == 1) printf("%s %s\n", (const char *)ctx, values[0]);
  else if (n == 8 && !strcmp(values[1], "IntegrityCk") && !strcmp(values[6], "0"))
    printf("ROOTS %s\n", values[5]);
  return 0;
}
int main(int argc, char **argv) {
  if (argc != 4) return 2;
  if (strcmp(argv[3], "quick_check") && strcmp(argv[3], "integrity_check")) return 2;
  target = atoi(argv[2]);
  require(sqlite3_config(SQLITE_CONFIG_GETMALLOC, &original));
  sqlite3_mem_methods observed = original;
  observed.xMalloc = allocate;
  require(sqlite3_config(SQLITE_CONFIG_MALLOC, &observed));
  sqlite3 *db;
  require(sqlite3_open_v2(argv[1], &db, SQLITE_OPEN_READONLY, NULL));
  require(sqlite3_test_control(SQLITE_TESTCTRL_BENIGN_MALLOC_HOOKS, begin, end));
  printf("SOURCE %s\n", sqlite3_sourceid());
  armed = 1;
  require(sqlite3_exec(db, "SELECT name FROM main.sqlite_schema LIMIT 0", NULL, NULL, NULL));
  armed = 0;
  if (target && !denied) return 3;
  char *sql = sqlite3_mprintf("EXPLAIN PRAGMA main.%s;PRAGMA main.%s(2147483647)", argv[3], argv[3]);
  require(sqlite3_exec(db, sql, output, "ROW", NULL));
  sqlite3_free(sql);
  sql = sqlite3_mprintf("PRAGMA main.%s", argv[3]);
  require(sqlite3_exec(db, sql, output, "DEFAULT", NULL));
  sqlite3_free(sql);
  const char *labels[] = {"ONE", "TWO", "FOUR"};
  for (int i = 0; i < 3; ++i) {
    sql = sqlite3_mprintf("PRAGMA main.%s(%d)", argv[3], 1 << i);
    require(sqlite3_exec(db, sql, output, (void *)labels[i], NULL));
    sqlite3_free(sql);
  }
  require(sqlite3_close(db));
  return 0;
}
