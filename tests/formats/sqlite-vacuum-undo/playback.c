/* Test only. Inject one SQLite VFS error while the stock pager replays
 * the hot journal in check.py's private working directory. Single open
 * connection, one main file, at most one open journal at a time. */
#include <stdio.h>
#include <string.h>
#include "sqlite3.h"

static sqlite3_vfs *unix_vfs;
static sqlite3_io_methods db, journal;
static const sqlite3_io_methods *real_db;
static const char *fault;
static int injected, hits;

static int fail(int code) {
  ++hits;
  injected = code;
  return code;
}

static int sync_error(sqlite3_file *file, int flags) {
  (void)file;
  (void)flags;
  return fail(SQLITE_IOERR_FSYNC);
}

static int truncate_error(sqlite3_file *file, sqlite3_int64 size) {
  (void)file;
  (void)size;
  return fail(SQLITE_IOERR_TRUNCATE);
}

static int partial_write(sqlite3_file *file, const void *buf, int n, sqlite3_int64 off) {
  if (off != n) return real_db->xWrite(file, buf, n, off);
  /* The oversized trial first shrinks. Page one has already replayed. */
  int rc = real_db->xWrite(file, buf, n / 2, off);
  return rc == SQLITE_OK ? fail(SQLITE_IOERR_WRITE) : rc;
}

static int open_trial(sqlite3_vfs *vfs, sqlite3_filename path, sqlite3_file *file,
                      int flags, int *out) {
  (void)vfs;
  int rc = unix_vfs->xOpen(unix_vfs, path, file, flags, out);
  if (rc != SQLITE_OK) return rc;
  if (flags & SQLITE_OPEN_MAIN_DB) {
    real_db = file->pMethods;
    db = *real_db;
    if (!strcmp(fault, "partial")) db.xWrite = partial_write;
    if (!strcmp(fault, "truncate")) db.xTruncate = truncate_error;
    if (!strcmp(fault, "db-sync")) db.xSync = sync_error;
    file->pMethods = &db;
  } else if ((flags & SQLITE_OPEN_MAIN_JOURNAL) && !strcmp(fault, "journal-sync")) {
    journal = *file->pMethods;
    journal.xSync = sync_error;
    file->pMethods = &journal;
  }
  return SQLITE_OK;
}

static int delete_error(sqlite3_vfs *vfs, const char *path, int sync_dir) {
  (void)vfs;
  (void)path;
  (void)sync_dir;
  return fail(SQLITE_IOERR_DELETE);
}

int main(int argc, char **argv) {
  if (argc != 2) return 1;
  fault = argv[1];
  unix_vfs = sqlite3_vfs_find("unix");
  if (!unix_vfs) return 1;
  sqlite3_vfs vfs = *unix_vfs;
  vfs.zName = "playback-test";
  vfs.pNext = NULL;
  vfs.xOpen = open_trial;
  if (!strcmp(fault, "delete")) vfs.xDelete = delete_error;
  if (sqlite3_vfs_register(&vfs, 0) != SQLITE_OK) return 1;

  sqlite3 *conn = NULL;
  int rc = sqlite3_open_v2("trial", &conn, SQLITE_OPEN_READWRITE | SQLITE_OPEN_EXRESCODE, vfs.zName);
  if (rc == SQLITE_OK) rc = sqlite3_exec(conn, "PRAGMA integrity_check", NULL, NULL, NULL);
  int closed = sqlite3_close(conn);
  if (hits != 1 || rc != injected || closed != SQLITE_OK) {
    fprintf(stderr, "%s: %d faults, injected %d, got %d, close %d\n", fault, hits, injected, rc, closed);
    return 1;
  }
  return 0;
}
