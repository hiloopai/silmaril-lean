#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../../.."
lake=${LAKE:-lake}
"$lake" --wfail build +SqliteSession.ImmutableSnapshot:c.o +Silmaril.Numeric.Ieee754.Decimal \
  +Silmaril.Formats.Sqlite.File.Freeblocks.Defs +Silmaril.Formats.Sqlite.Integrity.Interior.Defs \
  +Silmaril.Formats.Sqlite.Integrity.Overflow.Defs
d=$(mktemp -d)
trap 'rm -rf -- "$d"' EXIT

# #10177 is independent of the file-session stack. Compile its pinned module
# only in scratch, without installing a pager in this checkout.
rev=49f5f2676ed512939a4872e86020110c288fd9e8
path=Silmaril/Formats/Sqlite/BTree/Rowid/Defs.lean
if git cat-file -e "$rev:$path" 2>/dev/null; then
  git show "$rev:$path" > "$d/Physical.lean"
else
  git init -q "$d/source"
  git -C "$d/source" fetch -q --depth=1 "$(git remote get-url origin)" "$rev"
  git -C "$d/source" show "$rev:$path" > "$d/Physical.lean"
fi
opts=(-DautoImplicit=false -DwarningAsError=true)
"$lake" env lean "${opts[@]}" -R "$d" -o "$d/Physical.olean" "$d/Physical.lean"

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
SELECT * FROM sqlite_sequence ORDER BY rowid;
SELECT rowid, label FROM big ORDER BY rowid DESC;
SELECT bytes FROM big WHERE rowid=500;
SQL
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
  LEAN_PATH="$d" "$lake" env lean "${opts[@]}" --run tests/formats/sqlite-immutable/Check.lean \
    "$db" "$d/query.sql" "$clean" > "$d/actual" || { cat "$d/actual"; exit 1; }
  diff -u "$d/expected" "$d/actual"
  sha256sum -c --quiet "$d/hash"
  echo "SQLite 3.54.1 matched $size-byte $enc catalog and queries. Logical roots checked. Both inputs unchanged."
done
