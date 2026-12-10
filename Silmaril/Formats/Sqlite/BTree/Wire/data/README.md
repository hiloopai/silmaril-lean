# SQLite b-tree wire fixtures

These databases were written by the repository-pinned SQLite 3.54.1 shell
(Fossil check-in `555e07ef33f69a09…`) through SQLite APIs only.  No database
bytes were edited.  They are used by `Wire/Checks.lean` for concrete wire-reader
coverage that is not available from arithmetic helpers alone.

| File | Pages | Purpose | SHA-256 |
| --- | ---: | --- | --- |
| `page65536.db` | 2 | Actual 65536-byte page-size image (header field `1`), schema page and table root | `e34bc0363865bedfa62f6a18bb9cabc0e1afbb40afd83c6c87bebead84c71370` |
| `reserve32.db` | 2 | Actual nonzero reserved-byte image (`reserved = 32`, usable size `480`) with 32-byte reserved tails | `5792c0173f892ad2991e2a1ff972bd819284fe106dcc7b56a8419e9a67b20daf` |

To regenerate outside this repository:

```sh
set -eu
corpus=<repo>/corpus/variants/sqlite/3.54.1/default/x86_64/O2/unstripped
scratch=<empty-scratch-dir>
out=<output-dir>
mkdir -p "$scratch" "$out"
ln -sf "$corpus/libsqlite3.so" "$scratch/libsqlite3.so.0"
run() { LD_LIBRARY_PATH="$scratch" "$corpus/sqlite3" -init /dev/null -batch -bail "$@"; }

run "$out/page65536.db" <<'SQL'
PRAGMA page_size=65536;
PRAGMA journal_mode=DELETE;
PRAGMA auto_vacuum=NONE;
CREATE TABLE t(id INTEGER PRIMARY KEY, v TEXT);
INSERT INTO t VALUES (1,'alpha'),(2,'beta');
PRAGMA integrity_check;
SQL

run "$out/reserve32.db" <<'SQL'
PRAGMA page_size=512;
.filectrl reserve_bytes 32
PRAGMA journal_mode=DELETE;
PRAGMA auto_vacuum=NONE;
CREATE TABLE r(id INTEGER PRIMARY KEY, v TEXT);
INSERT INTO r VALUES (1,'reserved'),(2,'tail');
PRAGMA integrity_check;
SQL

sha256sum "$out"/*.db
```

Concrete valid-SQLite reading gaps after this fixture set:

- actual 65536-byte pages with interior pages, overflow chains, freeblocks, and
  index/WITHOUT ROWID roots (only leaf table pages are covered here);
- nonzero reserved-byte images with interior pages, index trees, overflow
  chains, and reserved-byte values other than 32 (only 512-byte pages with the
  minimum usable size 480 are covered here);
- auto-vacuum pointer-map pages, WAL/recovery context, and hot-journal handling
  (operation/recovery layers, not page-local wire framing);
- page-local freeblock-chain coverage and fragment accounting (currently left to
  existing physical/integrity callers);
- collation/schema meaning and record-value materialization (catalog/row layers,
  not this wire layer);
- full-tree ownership/order/freelist accounting over these page views.
