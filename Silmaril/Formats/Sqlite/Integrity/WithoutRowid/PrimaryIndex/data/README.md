# WITHOUT ROWID primary-index scan fixtures

These databases were written by the repository-pinned SQLite 3.54.1 shell
(Fossil check-in `555e07ef33f69a09…`), through ordinary SQL only.  The build
record is `corpus/variants/sqlite/3.54.1/default/x86_64/O2/build.json`:

- source zip SHA-256: `0a9c8e34352dad46006aa82836d5383bff9dc6bc9ce5a60553c05aa30e6ad1f9`
- `sqlite3.c` SHA-256: `0c657666d819f261cc4007526ad57e1669de9949df7a8ea847aa284a2bf0ee52`
- shell SHA-256: `26c71865aa7f7ce686f47e8b3c306b98b3d7fb3b181a759f388bb01284c1b870`
- `libsqlite3.so` SHA-256: `fcdd0cd75ea98cee14f2743832c6ad2ed4dd4229e2b5093f8bce7dc33c9c17f8`

All files use 512-byte pages, rollback-journal format, no auto-vacuum and no
WAL.  Native `PRAGMA integrity_check` returned `ok` for each.

| File | Pages | Purpose | SHA-256 |
| --- | ---: | --- | --- |
| `composite.db` | 2 | true composite `PRIMARY KEY(a,b) WITHOUT ROWID` | `2e74300c321659e64da5892620faa40558d5e2056b1fca214951ffc52ac65783` |
| `reordered.db` | 2 | declared columns `(c,a,b,d)`, physical PK payload order `(b,a,c,d)` | `fb8b82f89f617a8c88537720122f1bbd3a16ec1d8669504cffd879f0b45c133e` |
| `multipage.db` | 10 | multi-page index b-tree with seven interior payload records | `82e6013ac1213ccb46108e33fa0ba419e561ff2f599cce61819ee904fca8b949` |
| `overflow.db` | 83 | large WITHOUT ROWID records spilling from leaves and interior cells | `e332402b053c389c84f9db7764fa3a87a4f652e2bf1973dd6df6adfa136f4328` |

To regenerate outside this repository, save this block as `generate.sh` and run
`sh generate.sh <repo>/corpus/variants/sqlite/3.54.1/default/x86_64/O2/unstripped <empty-scratch-dir> <out-dir>`.
It prints the file hashes and native verdicts; compare them with the table
above.

```sh
#!/bin/sh
set -eu
corpus=$1
scratch=$2
out=$3
mkdir -p "$scratch" "$out"
ln -sf "$corpus/libsqlite3.so" "$scratch/libsqlite3.so.0"
run() { LD_LIBRARY_PATH="$scratch" "$corpus/sqlite3" -init /dev/null -batch -bail "$@"; }

run "$out/composite.db" <<'SQL'
PRAGMA page_size=512;
PRAGMA journal_mode=DELETE;
PRAGMA auto_vacuum=NONE;
CREATE TABLE t(a INTEGER NOT NULL,b INTEGER NOT NULL,c TEXT,PRIMARY KEY(a,b)) WITHOUT ROWID;
INSERT INTO t VALUES (1,1,'one-one'),(1,2,'one-two'),(2,1,'two-one'),(3,5,'three-five');
PRAGMA integrity_check;
SQL

run "$out/reordered.db" <<'SQL'
PRAGMA page_size=512;
PRAGMA journal_mode=DELETE;
PRAGMA auto_vacuum=NONE;
CREATE TABLE r(c TEXT,a INTEGER NOT NULL,b INTEGER NOT NULL,d INTEGER,PRIMARY KEY(b,a)) WITHOUT ROWID;
INSERT INTO r VALUES ('c11',11,2,901),('c12',12,1,902),('c13',13,2,903),('c14',14,3,904);
PRAGMA integrity_check;
SQL

run "$out/multipage.db" <<'SQL'
PRAGMA page_size=512;
PRAGMA journal_mode=DELETE;
PRAGMA auto_vacuum=NONE;
CREATE TABLE m(a INTEGER NOT NULL,b INTEGER NOT NULL,c TEXT,PRIMARY KEY(a,b)) WITHOUT ROWID;
WITH RECURSIVE n(x) AS (VALUES(1) UNION ALL SELECT x+1 FROM n WHERE x<220)
INSERT INTO m SELECT x/10, x%10, printf('row-%03d',x) FROM n;
PRAGMA integrity_check;
SQL

run "$out/overflow.db" <<'SQL'
PRAGMA page_size=512;
PRAGMA journal_mode=DELETE;
PRAGMA auto_vacuum=NONE;
CREATE TABLE o(k TEXT NOT NULL,n INTEGER NOT NULL,v TEXT,PRIMARY KEY(k,n)) WITHOUT ROWID;
WITH RECURSIVE n(x) AS (VALUES(1) UNION ALL SELECT x+1 FROM n WHERE x<36),
chars(s) AS (VALUES('abcdefghijklmnopqrstuvwxyz0123456789,'))
INSERT INTO o SELECT printf('k%02d-%s',x,substr((SELECT group_concat(s,'') FROM chars, n AS n2 LIMIT 1),1,1)), x,
       substr(replace(hex(zeroblob(700 + x*13)),'00','abcdefghij'),1,700 + x*13)
FROM n;
PRAGMA integrity_check;
SQL

sha256sum "$out"/*.db
for db in "$out"/*.db; do
  echo "--- $db"
  run "$db" "select name, rootpage, sql from sqlite_schema order by rowid; pragma page_count; pragma integrity_check;"
done
```
