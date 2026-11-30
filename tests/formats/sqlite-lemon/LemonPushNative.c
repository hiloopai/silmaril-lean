#include "push-trace.h"
#define PUSH_TRACE_MINOR(minor) do { \
  Token trace_token = (minor); \
  if (!trace_token.n) putchar('-'); \
  for (unsigned i = 0; i < trace_token.n; ++i) \
    printf("%02x", (unsigned char)trace_token.z[i]); \
} while (0)

#include "sqlite3-trace.c"

static void run(sqlite3 *db, const char *label, const char *sql,
                int expected, int autocommit){
  printf("case %s %d\n", label, YYSTACKDEPTH);
  push_trace_enabled = 1;
  char *message = 0;
  int rc = sqlite3_exec(db, sql, 0, 0, &message);
  push_trace_enabled = 0;
  if (push_trace_depth != 0) abort();
  int actual = sqlite3_get_autocommit(db);
  if (rc != expected || actual != autocommit) {
    fprintf(stderr, "%s: SQLite %d, autocommit %d (%s)\n", label, rc, actual,
            message ? message : "no error");
    abort();
  }
  printf("driver %d %d\n", rc, actual);
  sqlite3_free(message);
}

int main(void){
  sqlite3 *db = 0;
  if (sqlite3_open(":memory:", &db) != SQLITE_OK) abort();
  if (sqlite3_exec(db, "PRAGMA schema_version", 0, 0, 0) != SQLITE_OK) abort();
  run(db, "empty-accept", ";", SQLITE_OK, 1);
  run(db, "begin", "BEGIN IMMEDIATE TRANSACTION;", SQLITE_OK, 0);
  run(db, "savepoint-fallback", "SAVEPOINT deferred;", SQLITE_OK, 0);
  run(db, "rollback-to", "ROLLBACK TRANSACTION TO SAVEPOINT deferred;", SQLITE_OK, 0);
  run(db, "release", "RELEASE SAVEPOINT deferred;", SQLITE_OK, 0);
  run(db, "end", "END TRANSACTION txn;", SQLITE_OK, 1);
  run(db, "commit-outside", "COMMIT;", SQLITE_ERROR, 1);
  run(db, "begin-near-miss", "BEGIN EXCLUSIVE IMMEDIATE;", SQLITE_ERROR, 1);
  run(db, "rollback-near-miss", "ROLLBACK TO;", SQLITE_ERROR, 1);
  run(db, "release-incomplete", "RELEASE SAVEPOINT", SQLITE_ERROR, 1);
  run(db, "delete-limit", "DELETE FROM missing ORDER BY id LIMIT 1;", SQLITE_ERROR, 1);
  run(db, "ordered-set", "SELECT nosuch(0.5) WITHIN GROUP (ORDER BY 1);", SQLITE_ERROR, 1);
  if (sqlite3_close(db) != SQLITE_OK) abort();
}
