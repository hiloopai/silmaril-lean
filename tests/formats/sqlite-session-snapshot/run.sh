#!/usr/bin/env bash
# Linux x86-64. All database writes are confined to a new scratch directory.
set -euo pipefail
cd "$(dirname "$0")/../../.."

lake=${LAKE:-lake}
"$lake" build --wfail +SqliteCreate.Session.Input +SqliteCreate.Session.LeafSnapshot:c.o \
  +Silmaril.Formats.Sqlite.File.LeafCatalog.Tests

oracle="$PWD/corpus/elf/sqlite/x86_64"
(cd "$oracle" && sha256sum -c SHA256SUMS)
d=$(mktemp -d)
trap 'rm -rf -- "$d"' EXIT
ln -s "$oracle/libsqlite3.so" "$d/libsqlite3.so.0"
sql() { LD_LIBRARY_PATH="$d" "$oracle/sqlite3" -batch -bail -init /dev/null "$@"; }
version=$(sql --version)
test "${version%% *}" = 3.54.1

# Both engines consume these exact CREATEs, INSERTs and SELECTs.
cat >"$d/setup.sql" <<'SQL'
CREATE TABLE "Items"("select" TEXT NOT NULL, "Id" INTEGER PRIMARY KEY NOT NULL, "score" REAL, "b" BLOB) STRICT;
CREATE TABLE "Bag"("v" ANY) STRICT;
INSERT INTO Items VALUES('λ',NULL,2,X'00ff'),('low',-9223372036854775808,1.5,NULL),('high',9223372036854775807,NULL,X'');
INSERT INTO Bag VALUES('000123'),(7),(7.0),(X'0080'),(NULL);
SQL
cat >"$d/query.sql" <<'SQL'
SELECT rowid, id, "select", score, b FROM items ORDER BY id DESC;
SELECT "select" FROM Items WHERE rowid=1;
SELECT rowid,v FROM Bag ORDER BY rowid;
SQL
native() {
  { echo 'PRAGMA page_size=512; PRAGMA auto_vacuum=0;'; cat; } | sql "$d/$1.db"
}
{ cat "$d/setup.sql"; echo 'PRAGMA user_version=17; PRAGMA application_id=1234;'; } | native native
native spelling <<'SQL'
CREATE TABLE sample(id INTEGER PRIMARY KEY, amount INTEGER NOT NULL) STRICT;
CREATE TABLE "Ints"("n" INT NOT NULL) STRICT;
INSERT INTO sample VALUES(-5,42);
INSERT INTO Ints(rowid,n) VALUES(-9223372036854775808,1),(-7,2),(9223372036854775807,3);
SQL
native ordinary <<'SQL'
CREATE TABLE "t"("i" INTEGER);
SQL
native shadow <<'SQL'
CREATE TABLE "t"("OiD" TEXT) STRICT;
SQL
sha256sum "$d"/*.db >"$d/inputs"
"$lake" env lean -DautoImplicit=false -DwarningAsError=true --run \
  tests/formats/sqlite-session-snapshot/Check.lean "$d"

observe() {
  sql -readonly -quote -header "$d/$1.db" <<'SQL'
SELECT rowid,* FROM sqlite_schema ORDER BY rowid;
PRAGMA user_version;
PRAGMA application_id;
PRAGMA schema_version;
SQL
}
for db in native lean packed repacked; do
  cmp -n 100 "$d/native.db" "$d/$db.db"
  {
    observe "$db"
    sql -readonly -quote -header "$d/$db.db" <"$d/query.sql"
    sql -readonly -quote "$d/$db.db" <<'SQL'
PRAGMA table_xinfo(Items);
PRAGMA table_xinfo(Bag);
SELECT typeof(Id),typeof("select"),typeof(score),typeof(b),hex(b) FROM Items ORDER BY rowid;
SELECT typeof(v),hex(v) FROM Bag ORDER BY rowid;
SQL
  } >"$d/$db.txt"
  diff -u "$d/native.txt" "$d/$db.txt"
done

for db in spelling preserved; do
  cmp -n 100 "$d/spelling.db" "$d/$db.db"
  {
    observe "$db"
    sql -readonly -quote "$d/$db.db" 'SELECT rowid,* FROM sample; SELECT rowid,n FROM Ints ORDER BY rowid;'
  } >"$d/$db.txt"
done
diff -u "$d/spelling.txt" "$d/preserved.txt"
test "$(sql -readonly "$d/edited.db" 'SELECT rowid,rootpage,sql FROM sqlite_schema ORDER BY rowid;')" = \
'1|2|CREATE TABLE "Ints"("n" INT NOT NULL) STRICT
2|3|CREATE TABLE "sample"("v" TEXT) STRICT'
test "$(sql -readonly "$d/edited.db" 'SELECT rowid,n FROM Ints ORDER BY rowid; SELECT v FROM sample;')" = \
$'-9223372036854775808|1\n-7|9\n9223372036854775807|3\nnew'
for db in native lean packed repacked spelling preserved edited empty; do
  test "$(sql -readonly "$d/$db.db" 'PRAGMA integrity_check;')" = ok
done
sha256sum -c --quiet "$d/inputs"
echo "SQLite 3.54.1 matched schema, headers and typed queries. Eight integrity checks passed. Inputs unchanged."
