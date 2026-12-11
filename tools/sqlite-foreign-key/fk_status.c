/* Test-only SQL access to the public per-connection deferred FK flag.
 * Link to the same pinned library as CPython. No SQLite internals. */
#include "sqlite3.h"

static void status(sqlite3_context *ctx, int argc, sqlite3_value **argv) {
  int current, high;
  (void)argc;
  (void)argv;
  int rc = sqlite3_db_status(sqlite3_context_db_handle(ctx),
                             SQLITE_DBSTATUS_DEFERRED_FKS, &current, &high, 0);
  if (rc == SQLITE_OK) sqlite3_result_int(ctx, current);
  else sqlite3_result_error_code(ctx, rc);
}

int sqlite3_extension_init(sqlite3 *db, char **error, const sqlite3_api_routines *api) {
  (void)error;
  (void)api;
  return sqlite3_create_function(db, "test_fk_status", 0, SQLITE_UTF8 | SQLITE_DIRECTONLY,
                                 0, status, 0, 0);
}
