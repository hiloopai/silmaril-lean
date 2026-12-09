/* Finite observations of the pinned library on a known schema, not a SQL filter. */
#include <sqlite3.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define CHECK(expr) do { if (!(expr)) { \
  fprintf(stderr, "line %d failed: %s\n", __LINE__, #expr); exit(1); \
} } while (0)

static void configure(sqlite3 *db) {
  static const int flags[][2] = {
    {SQLITE_DBCONFIG_DEFENSIVE, 1}, {SQLITE_DBCONFIG_TRUSTED_SCHEMA, 0},
    {SQLITE_DBCONFIG_ENABLE_TRIGGER, 0}, {SQLITE_DBCONFIG_ENABLE_VIEW, 0},
    {SQLITE_DBCONFIG_ENABLE_LOAD_EXTENSION, 0},
    {SQLITE_DBCONFIG_ENABLE_ATTACH_WRITE, 0}, {SQLITE_DBCONFIG_ENABLE_ATTACH_CREATE, 0}
  };
  static const int caps[][2] = {
    {SQLITE_LIMIT_LENGTH, 1000000}, {SQLITE_LIMIT_SQL_LENGTH, 100000},
    {SQLITE_LIMIT_COLUMN, 100}, {SQLITE_LIMIT_EXPR_DEPTH, 10},
    {SQLITE_LIMIT_PARSER_DEPTH, 100}, {SQLITE_LIMIT_COMPOUND_SELECT, 3},
    {SQLITE_LIMIT_VDBE_OP, 25000}, {SQLITE_LIMIT_FUNCTION_ARG, 8},
    {SQLITE_LIMIT_ATTACHED, 0}, {SQLITE_LIMIT_LIKE_PATTERN_LENGTH, 50},
    {SQLITE_LIMIT_VARIABLE_NUMBER, 10}, {SQLITE_LIMIT_TRIGGER_DEPTH, 10},
    {SQLITE_LIMIT_SCHEMA, 100}
  };
  for (size_t i = 0; i < sizeof flags / sizeof *flags; i++) {
    int actual = -1;
    CHECK(sqlite3_db_config(db, flags[i][0], flags[i][1], &actual) == SQLITE_OK);
    CHECK(actual == flags[i][1]);
  }
  for (size_t i = 0; i < sizeof caps / sizeof *caps; i++) {
    CHECK(sqlite3_limit(db, caps[i][0], caps[i][1]) >= 0);
    CHECK(sqlite3_limit(db, caps[i][0], -1) == caps[i][1]);
  }
}

/* Expect either no rows or exactly one non-NULL column in one row. */
static void check_result(sqlite3 *db, const char *sql, const char *expected) {
  sqlite3_stmt *s = NULL;
  CHECK(sqlite3_prepare_v3(db, sql, -1, SQLITE_PREPARE_NO_VTAB, &s, NULL) == SQLITE_OK);
  if (expected) {
    CHECK(sqlite3_step(s) == SQLITE_ROW && sqlite3_column_count(s) == 1);
    const unsigned char *value = sqlite3_column_text(s, 0);
    CHECK(value && strcmp((const char *)value, expected) == 0);
  }
  CHECK(sqlite3_step(s) == SQLITE_DONE);
  CHECK(sqlite3_finalize(s) == SQLITE_OK);
}

static int same(const char *a, const char *b) {
  return a && sqlite3_stricmp(a, b) == 0;
}

/* Observe signatures directly during trusted setup. */
static void check_functions(sqlite3 *db) {
  static const char *names[] = {"typeof", "length", "ifnull"};
  static const int arities[] = {1, 1, 2};
  int seen[3] = {0};
  sqlite3_stmt *s = NULL;
  CHECK(sqlite3_prepare_v2(db, "PRAGMA function_list", -1, &s, NULL) == SQLITE_OK);
  int rc;
  while ((rc = sqlite3_step(s)) == SQLITE_ROW) {
    for (int i = 0; i < 3; i++) {
      if (!same((const char *)sqlite3_column_text(s, 0), names[i])) continue;
      CHECK(sqlite3_column_int(s, 1) == 1);
      CHECK(same((const char *)sqlite3_column_text(s, 2), "s"));
      CHECK(sqlite3_column_int(s, 4) == arities[i]);
      seen[i]++;
    }
  }
  CHECK(rc == SQLITE_DONE && seen[0] == 1 && seen[1] == 1 && seen[2] == 1);
  CHECK(sqlite3_finalize(s) == SQLITE_OK);
}

/* SQLITE_FUNCTION gives a name only. The test SQL below has known arities. */
static int authorize(void *ctx, int action, const char *a, const char *b,
                     const char *db, const char *origin) {
  if (origin) return SQLITE_DENY;
  if (action == SQLITE_SELECT) return SQLITE_OK;
  if (action == SQLITE_READ && same(db, "main") && same(a, "t") && same(b, "v"))
    return SQLITE_OK;
  if (action == SQLITE_FUNCTION &&
      (same(b, "typeof") || same(b, "length") || same(b, "ifnull")))
    return SQLITE_OK;
  *(int *)ctx = action;
  return SQLITE_DENY;
}

static int cancel(void *ctx) {
  (void)ctx;
  return 1;
}

int main(int argc, char **argv) {
  sqlite3 *db = NULL;
  CHECK(argc == 2 && sqlite3_libversion_number() == 3054001);
  CHECK(strcmp(sqlite3_sourceid(), SQLITE_SOURCE_ID) == 0);
  CHECK(sqlite3_config(SQLITE_CONFIG_MMAP_SIZE, (sqlite3_int64)0, (sqlite3_int64)0) == SQLITE_OK);
  CHECK(sqlite3_open(argv[1], &db) == SQLITE_OK);
  CHECK(sqlite3_exec(db, "CREATE TABLE t(v TEXT); INSERT INTO t VALUES('λ')",
                     NULL, NULL, NULL) == SQLITE_OK);
  CHECK(sqlite3_close(db) == SQLITE_OK);

  CHECK(sqlite3_open_v2(argv[1], &db, SQLITE_OPEN_READONLY, NULL) == SQLITE_OK);
  configure(db);
  CHECK(sqlite3_db_readonly(db, "main") == 1);
  check_result(db, "PRAGMA main.quick_check", "ok");
  check_result(db, "PRAGMA cell_size_check=ON", NULL);
  check_result(db, "PRAGMA query_only=ON", NULL);
  check_result(db, "PRAGMA cell_size_check", "1");
  check_result(db, "PRAGMA query_only", "1");
  check_result(db, "PRAGMA trusted_schema", "0");
  check_result(db, "PRAGMA main.mmap_size", "0");
  check_result(db, "PRAGMA main.integrity_check", "ok");
  check_result(db, "PRAGMA main.foreign_key_check", NULL);

  check_functions(db);

  int denied = 0;
  CHECK(sqlite3_set_authorizer(db, authorize, &denied) == SQLITE_OK);
  check_result(db, "SELECT typeof(NULL)", "null");
  check_result(db, "SELECT length(v) FROM t", "1");
  check_result(db, "SELECT length(CAST(x'cebb007a' AS TEXT))", "1");
  check_result(db, "SELECT length(x'0001')", "2");
  check_result(db, "SELECT typeof(length(NULL))", "null");
  check_result(db, "SELECT ifnull(NULL, 7)", "7");
  check_result(db, "SELECT ifnull(?10, 8)", "8");
  CHECK(sqlite3_exec(db, "SELECT ?11", NULL, NULL, NULL) == SQLITE_ERROR);
  CHECK(denied == 0);
  CHECK(sqlite3_exec(db, "SELECT upper('a')", NULL, NULL, NULL) != SQLITE_OK);
  CHECK(denied == SQLITE_FUNCTION);
  CHECK(sqlite3_exec(db, "PRAGMA query_only", NULL, NULL, NULL) == SQLITE_AUTH);
  CHECK(denied == SQLITE_PRAGMA);
  sqlite3_progress_handler(db, 1, cancel, NULL);
  CHECK(sqlite3_exec(db, "SELECT 1", NULL, NULL, NULL) == SQLITE_INTERRUPT);
  CHECK(sqlite3_close(db) == SQLITE_OK);
  printf("PASS SQLite %s (%s)\n", sqlite3_libversion(), sqlite3_sourceid());
  return 0;
}
