# Stock SQLite rollback captures

The pinned [3.54.1 amalgamation](../../../../../corpus/sqlite/upstream.sha256)
on x86-64 Linux wrote these captures through ordinary SQL. Both files are
unaltered copies. The nonce is random, so regeneration gives equivalent
layouts with different checksums and hashes.

| File | Bytes | SHA-256 |
| --- | ---: | --- |
| sentinel.bin | 1032 | `e37116d409116244325536967da140b4b494bcc8bd404f6441610c1b560bdbb4` |
| spill.bin | 17928 | `a970f1e393d72bb100b2ca5be34eafe3ab6c0d3a55868e04212011423a581343` |

With 512-byte sectors, the first capture contains one original page.
The second has eleven activated one-record segments and an inactive final
header at 16896. The first 16392 bytes end immediately after record eleven.
The checks take prefix slices, mutate bytes and construct super-journal
footers in memory. The footers are synthetic.

Build a stock shell from the repository root. Save the generator below as
`generate.sh` outside the checkout and use an empty output directory.

```sh
out=$(mktemp -d)
src=corpus/sqlite/upstream/sqlite-amalgamation-3540100
gcc -O1 -o "$out/sqlite3" "$src/shell.c" "$src/sqlite3.c" -lm -lpthread -ldl
sh generate.sh "$out/sqlite3" "$out"
```

The generator works in a new temporary directory and rolls back both edits.

```sh
set -eu
sqlite=$1
out=$2
dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT
cd "$dir"
"$sqlite" -batch -bail fresh.db <<'SQL'
PRAGMA page_size=512;
PRAGMA journal_mode=DELETE;
CREATE TABLE t(k INTEGER PRIMARY KEY, v TEXT);
INSERT INTO t VALUES(1, printf('%0400d',1));
PRAGMA synchronous=OFF;
BEGIN;
UPDATE t SET v='edited';
.system cp fresh.db-journal sentinel.bin
ROLLBACK;
PRAGMA synchronous=FULL;
WITH RECURSIVE n(i) AS (VALUES(2) UNION ALL SELECT i+1 FROM n WHERE i<12)
INSERT INTO t SELECT i, printf('%0400d',i) FROM n;
PRAGMA cache_size=2;
BEGIN;
UPDATE t SET v=printf('%0400d',k+100);
.system cp fresh.db-journal spill.bin
ROLLBACK;
SQL
cp sentinel.bin spill.bin "$out"
```
