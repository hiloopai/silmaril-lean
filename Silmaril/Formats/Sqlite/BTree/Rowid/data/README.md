# Rowid cursor fixtures

These files are ordinary SQLite database images generated with Python's `sqlite3`
module linked against SQLite 3.46.1. They are committed as read-only fixtures;
the rowid cursor tests parse these bytes directly and do not repack or synthesize
success-path samples.

## `rowid-signed-overflow.db`

Generation summary:

```sql
PRAGMA page_size=512;
PRAGMA auto_vacuum=NONE;
VACUUM;
CREATE TABLE t(v TEXT NOT NULL);
```

Rows are inserted with explicit signed rowids:

- `-9223372036854775808`, `-1000`, every integer from `-80` through `80`,
  `128`, `300`, and `9223372036854775807`.
- Rowid `300` carries a 1409-byte ASCII text value (`"overflow:"` plus 1400
  digits), forcing a table-leaf overflow chain.

SQLite oracle:

- `SELECT rootpage FROM sqlite_schema WHERE name = 't'` → `2`.
- `PRAGMA page_size` → `512`.
- `PRAGMA page_count` → `12`.
- Page 2 is a table interior b-tree page; pages 10 and 11 are overflow pages.
- `SELECT rowid FROM t ORDER BY rowid` is exactly the signed rowid list above.

SHA-256: `cf43e8c8532ceeb5ed56b2bd5b112561e6d01862daa487e3e45ee8d37423ee97`.

## `rowid-page4096.db`

Generation summary:

```sql
PRAGMA page_size=4096;
PRAGMA auto_vacuum=NONE;
VACUUM;
CREATE TABLE t(v TEXT NOT NULL);
INSERT INTO t(rowid, v) VALUES
  (-2, 'minus-two'),
  (1, 'one'),
  (127, 'one-byte-boundary'),
  (128, 'two-byte-boundary');
```

SQLite oracle:

- `SELECT rootpage FROM sqlite_schema WHERE name = 't'` → `2`.
- `PRAGMA page_size` → `4096`.
- `PRAGMA page_count` → `2`.
- `SELECT rowid FROM t ORDER BY rowid` → `[-2, 1, 127, 128]`.

SHA-256: `ec93093d12b84d72d6b7d4f39a82f5c45dc34836aa37c242141524fdf2787435`.
