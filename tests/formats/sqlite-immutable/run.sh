#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../../.."
lake=${LAKE:-lake}
"$lake" --wfail build sqlite_lean +SqliteCreate.Session.ImmutableSnapshot:c.o \
  +Silmaril.Formats.Sqlite.BTree.Rowid.Defs +Silmaril.Numeric.Ieee754.Decimal
d=$(mktemp -d)
trap 'rm -rf -- "$d"' EXIT
opts=(-DautoImplicit=false -DwarningAsError=true)
exe="$PWD/.lake/build/bin/sqlite_lean"

oracle="$PWD/corpus/elf/sqlite/x86_64"
(cd "$oracle" && sha256sum -c SHA256SUMS)
ln -s "$oracle/libsqlite3.so" "$d/libsqlite3.so.0"
sql() { LD_LIBRARY_PATH="$d" "$oracle/sqlite3" -batch -bail -init /dev/null "$@"; }
version=$(sql --version)
test "${version%% *}" = 3.54.1
cat > "$d/query.sql" <<'SQL'
SELECT rowid, type, name, tbl_name, rootpage, sql FROM sqlite_schema ORDER BY rowid;
SELECT * FROM sqlite_master ORDER BY rowid DESC;
SELECT rowid,id,n,score,b FROM items ORDER BY id DESC;
SELECT * FROM items WHERE ID=-9223372036854775808;
SELECT * FROM items WHERE rowid=14;
SELECT _rowid_, oid, id FROM items WHERE oid=0 ORDER BY _rowid_;
SELECT oid, _rowid_, k FROM plain ORDER BY oid DESC;
SELECT rowid,k,mixed,num FROM plain ORDER BY rowid;
SELECT rowid,k FROM backwards ORDER BY rowid;
SELECT * FROM added ORDER BY rowid;
SELECT * FROM spellings ORDER BY rowid;
SELECT * FROM typed ORDER BY rowid;
SELECT * FROM sqlite_sequence ORDER BY rowid;
SELECT rowid, label FROM big ORDER BY rowid DESC;
SELECT bytes FROM big WHERE rowid=500;
SQL
cli_queries=(
  "SELECT n FROM items WHERE rowid=9223372036854775807;"
  "SELECT k FROM plain ORDER BY rowid DESC;"
  "SELECT message,optional FROM added ORDER BY rowid;"
)
for config in '512 UTF-8' '4096 UTF-16le' '4096 UTF-16be'; do
  read -r size enc <<<"$config"
  db="$d/$enc.db"
  sql "$db" "PRAGMA page_size=$size; PRAGMA encoding='$enc'; CREATE TABLE gone(x);"
  sql "$db" <<'SQL'
CREATE TABLE Items(n VARCHAR(30) UNIQUE, "Id" INTEGER PRIMARY KEY, score DOUBLE PRECISION, b BLOB);
INSERT INTO Items VALUES('O''Brien',-9223372036854775808,2,X'00ff'),('λ🐈',0,1.5,NULL),('high',9223372036854775807,'mixed',X'');
CREATE TABLE plain(k INT PRIMARY KEY, mixed, num DECIMAL(10,2));
INSERT INTO plain VALUES(22,'00012','00012'),(NULL,3.5,'xyz'),(42,X'00',NULL);
DROP TABLE gone;
CREATE TABLE backwards(k INTEGER PRIMARY KEY DESC);
INSERT INTO backwards VALUES(42),(NULL);
CREATE INDEX ix_n ON Items(n);
CREATE VIEW display_items AS SELECT * FROM Items;
CREATE TRIGGER on_items AFTER DELETE ON Items BEGIN DELETE FROM plain; END;
CREATE TABLE added(x INTEGER PRIMARY KEY AUTOINCREMENT);
INSERT INTO added DEFAULT VALUES;
ALTER TABLE added ADD COLUMN message TEXT NOT NULL DEFAULT 'a,b''c';
ALTER TABLE added ADD COLUMN r REAL DEFAULT -7;
ALTER TABLE added ADD COLUMN b BLOB DEFAULT x'00FF';
ALTER TABLE added ADD COLUMN optional;
INSERT INTO added VALUES(NULL,'new',NULL,NULL,8);
CREATE TABLE spellings(a AnY, b, c VaRcHaR(30), d DoUbLe  PrEcIsIoN, e BLOBBY, f Decimal (10, 2), g FLOATING POINT);
INSERT INTO spellings VALUES('0007','0007',8,'3','5','6','7');
CREATE TABLE typed(a ANY, b iNt, c InTeGeR PRIMARY KEY, d ReAl) STRICT;
INSERT INTO typed VALUES('0007',7,-5,2);
CREATE TABLE shadow(oid TEXT);
CREATE TABLE generated_cols(x INT,y INT GENERATED ALWAYS AS (x+1) VIRTUAL);
CREATE TABLE no_rowid(k TEXT PRIMARY KEY) WITHOUT ROWID;
CREATE TABLE expr_default(t TEXT DEFAULT CURRENT_TIMESTAMP);
CREATE TABLE big(label TEXT,bytes BLOB);
WITH RECURSIVE n(i) AS (VALUES(1) UNION ALL SELECT i+1 FROM n WHERE i<500)
  INSERT INTO big SELECT 'entry-'||i, zeroblob(CASE WHEN i=500 THEN 9000 ELSE 1 END) FROM n;
SQL
  clean="$d/clean-$enc.db"
  sql "$clean" "PRAGMA page_size=$size; PRAGMA encoding='$enc'; CREATE TABLE items(id INTEGER PRIMARY KEY, label TEXT COLLATE NOCASE UNIQUE, n NUMERIC);"
  sql "$clean" <<'SQL'
CREATE TABLE other(x);
CREATE INDEX by_n ON items(n);
CREATE VIEW visible AS SELECT * FROM items;
INSERT INTO items VALUES(-4,'Ab','007');
ALTER TABLE items ADD COLUMN score REAL DEFAULT -3;
SQL
  sha256sum "$db" "$clean" > "$d/hash"
  test "$(sql -readonly "$clean" 'PRAGMA integrity_check;')" = ok
  test "$(sql -readonly "$db" 'PRAGMA integrity_check;')" = ok
  sql -readonly -quote -header "$db" < "$d/query.sql" > "$d/expected"
  "$lake" env lean "${opts[@]}" --run tests/formats/sqlite-immutable/Check.lean \
    "$db" "$d/query.sql" "$clean" > "$d/actual" || { cat "$d/actual"; exit 1; }
  diff -u "$d/expected" "$d/actual"

  : > "$d/cli.sql"
  : > "$d/cli.expected"
  for query in "${cli_queries[@]}"; do
    printf '%s\n' "$query" >> "$d/cli.sql"
    sql -readonly -json "$db" "$query" > "$d/sqlite-json"
    python3 -I - "$query" "$d/sqlite-json" >> "$d/cli.expected" <<'PY'
import json
import sys

sql = sys.argv[1]
with open(sys.argv[2], "r", encoding="utf-8") as f:
    data = json.load(f)
columns = list(data[0].keys()) if data else []
rows = [[row.get(column) for column in columns] for row in data]
print(json.dumps({"sql": sql, "kind": "rows", "detail": {"columns": columns, "rows": rows}},
                 separators=(",", ":"), ensure_ascii=False))
PY
  done
  "$exe" immutable "$db" < "$d/cli.sql" > "$d/cli.actual"
  diff -u "$d/cli.expected" "$d/cli.actual"
  "$exe" immutable "$db" "$(cat "$d/cli.sql")" > "$d/cli.arg"
  diff -u "$d/cli.expected" "$d/cli.arg"

  for reject in 'CREATE TABLE refused(x);' 'BEGIN;'; do
    if "$exe" immutable "$db" "$reject" > "$d/reject.out" 2> "$d/reject.err"; then
      echo "immutable CLI accepted refusal case: $reject" >&2
      exit 1
    fi
    grep -q '"kind":"error"' "$d/reject.out"
    sha256sum -c --quiet "$d/hash"
    for suffix in -journal -wal -shm; do test ! -e "$db$suffix"; done
  done
  for suffix in -journal -wal -shm; do
    : > "$db$suffix"
    if "$exe" immutable "$db" 'SELECT * FROM items;' > "$d/sidecar.out" 2> "$d/sidecar.err"; then
      echo "immutable CLI accepted sidecar $suffix" >&2
      exit 1
    fi
    grep -q 'SQLite sidecar present' "$d/sidecar.err"
    rm -f "$db$suffix"
    sha256sum -c --quiet "$d/hash"
  done
  echo "SQLite 3.54.1 matched $size-byte $enc catalog and queries. Logical roots checked. CLI read-only path unchanged."
done
