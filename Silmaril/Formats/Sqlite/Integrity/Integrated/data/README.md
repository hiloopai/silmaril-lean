# Stock-SQLite fixtures for the integrated verdicts

Every file here was written by SQLite 3.54.1 (Fossil check-in
`555e07ef33f69a09…`), built from the amalgamation this repository vendors at
`corpus/sqlite/upstream/sqlite-amalgamation-3540100/` (hashes in
`corpus/sqlite/upstream.sha256`), through ordinary SQL only. No database byte
was edited. All use 512-byte pages, no reserved bytes, a rollback journal and
no auto-vacuum. The data is benign: small integers, ASCII digits, two words.

| File | Pages | SHA-256 | integrity_check | quick_check | Verdict here |
|---|---|---|---|---|---|
| `integrated.db` | 5 | `3ed2ba1a83a83db29e3268b5fecda9bc7004a2df8154de19eedb361926cba9f5` | ok | ok | `pass` (kernel-checked) |
| `deep.db` | 80 | `b417f65f6b977c37d35b6b1655e19087045830033295709703141d3167dfd2a5` | ok | ok | `pass` (`#guard`) |
| `interior-freeblock.db` | 140 | `21552df75575ec954f4d065347d3e9b435c6c39f27ac5c7d7eff21a7b34d7043` | ok | ok | `unsupported interiorFreeblock` |
| `indexed.db` | 7 | `966d95ffe347bbc0657b3f658dcf872c5f64a3f03de656c76c9c2585420a59d4` | ok | ok | `unsupported index` |
| `overflow.db` | 7 | `a68bff3e9715468a53ef2338d747592d5d71e5078fc7888c3bcb05928042835a` | ok | ok | `unsupported (tableTree 3)` |
| `freelist.db` | 6 | `50e7e95f1b9b745d574953517891a653397795376e0929da93c3ba39fea4aead` | ok | ok | `pass` (`#guard`) |

`freelist.db` has a freelist of 3 pages; the others have none.

The generator lives here as a Markdown code block rather than a script file so
that `make scope` does not treat it as a build input. To regenerate, outside
the repository:

```sh
U=<repo>/corpus/sqlite/upstream/sqlite-amalgamation-3540100
gcc -O1 -DSQLITE_THREADSAFE=0 -DSQLITE_OMIT_LOAD_EXTENSION -I"$U" \
  "$U/shell.c" "$U/sqlite3.c" -lm -o sqlite3
./sqlite3 -version   # 3.54.1 2026-10-16 14:45:20 555e07ef33f6…
# save the block below as generate.sh, then:
sh generate.sh ./sqlite3 <output-dir>
```

It prints both pragmas, the page count and the freelist count of each file,
then the SHA-256 hashes; compare them with the table. Two runs give identical
files (the shell writes no timestamps into the database).

```sh
#!/bin/sh
# usage: generate.sh <sqlite3-3.54.1-shell> <output-dir>
set -eu
SQLITE=$1; OUT=$2
mkdir -p "$OUT"
make_db() {
  name=$1; shift
  rm -f "$OUT/$name"
  "$SQLITE" -batch "$OUT/$name" > /dev/null
}
COMMON="PRAGMA page_size=512;
PRAGMA auto_vacuum=NONE;
PRAGMA journal_mode=DELETE;"
TABLES="CREATE TABLE t(id INTEGER PRIMARY KEY,n INTEGER NOT NULL,x);
CREATE TABLE u(id INTEGER PRIMARY KEY,y);"
# integrated.db: t over a two-level tree (an interior root over two leaves),
# u in one leaf. Row 5 of t has n = 0, which schema format 4 stores without
# body bytes. Integer values keep the file small enough for kernel checking.
make_db integrated.db <<SQL
$COMMON
BEGIN;
$TABLES
WITH RECURSIVE k(i) AS (SELECT 1 UNION ALL SELECT i+1 FROM k WHERE i<40)
  INSERT INTO t SELECT i, CASE WHEN i=5 THEN 0 ELSE i*3 END, i*1000000000007 FROM k;
INSERT INTO u VALUES (1,'alpha'),(2,'beta'),(3,NULL);
COMMIT;
SQL
# deep.db: t over a three-level tree.
make_db deep.db <<SQL
$COMMON
BEGIN;
$TABLES
WITH RECURSIVE k(i) AS (SELECT 1 UNION ALL SELECT i+1 FROM k WHERE i<300)
  INSERT INTO t SELECT i, i, printf('%0100d', i) FROM k;
INSERT INTO u VALUES (1,'alpha');
COMMIT;
SQL
# interior-freeblock.db: the same shape with longer rows; balancing leaves a
# freeblock on an interior page of t.
make_db interior-freeblock.db <<SQL
$COMMON
BEGIN;
$TABLES
WITH RECURSIVE k(i) AS (SELECT 1 UNION ALL SELECT i+1 FROM k WHERE i<400)
  INSERT INTO t SELECT i, i, printf('%0140d', i) FROM k;
INSERT INTO u VALUES (1,'alpha');
COMMIT;
SQL
# Outside the class, each for one reason, all written by ordinary SQL.
make_db indexed.db <<SQL
$COMMON
BEGIN;
$TABLES
CREATE INDEX tn ON t(n);
WITH RECURSIVE k(i) AS (SELECT 1 UNION ALL SELECT i+1 FROM k WHERE i<24)
  INSERT INTO t SELECT i, i*3, printf('row-%036d', i) FROM k;
COMMIT;
SQL
make_db overflow.db <<SQL
$COMMON
BEGIN;
$TABLES
WITH RECURSIVE k(i) AS (SELECT 1 UNION ALL SELECT i+1 FROM k WHERE i<24)
  INSERT INTO t SELECT i, i*3, printf('row-%036d', i) FROM k;
INSERT INTO u VALUES (1, printf('%0600d', 1));
COMMIT;
SQL
make_db freelist.db <<SQL
$COMMON
BEGIN;
$TABLES
WITH RECURSIVE k(i) AS (SELECT 1 UNION ALL SELECT i+1 FROM k WHERE i<24)
  INSERT INTO t SELECT i, i*3, printf('row-%036d', i) FROM k;
COMMIT;
DELETE FROM t WHERE id > 8;
SQL
cd "$OUT"
for db in integrated.db deep.db interior-freeblock.db indexed.db overflow.db freelist.db; do
  for pragma in integrity_check quick_check page_count freelist_count; do
    printf '%s %s=%s\n' "$db" "$pragma" "$("$SQLITE" -batch "$db" "PRAGMA $pragma")"
  done
done
sha256sum integrated.db deep.db interior-freeblock.db indexed.db overflow.db freelist.db
```
