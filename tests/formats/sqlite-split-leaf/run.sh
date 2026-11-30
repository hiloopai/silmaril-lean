#!/usr/bin/env bash
# Answer point queries on a 512-byte leaf written by the pinned SQLite from two
# ordered modeled reads, and compare with that SQLite's own answers.
set -euo pipefail
cd "$(dirname "$0")/../../.."

lake=${LAKE:-lake}
corpus=$PWD/corpus/elf/sqlite/x86_64
(cd "$corpus" && sha256sum -c --quiet SHA256SUMS)
scratch=$(mktemp -d)
trap 'rm -rf -- "$scratch"' EXIT
ln -s "$corpus/libsqlite3.so" "$scratch/libsqlite3.so.0"
sqlite() { LD_LIBRARY_PATH="$scratch" "$corpus/sqlite3" -init /dev/null "$@"; }
version=$(sqlite --version)
test "${version%% *}" = 3.54.1

# The first row is stored at the end of the page. Its body `01 00` makes the
# last byte of the file a real zero.
database=$scratch/leaf.sqlite
sqlite "$database" "
  PRAGMA page_size=512;
  CREATE TABLE sample(id INTEGER PRIMARY KEY, amount INTEGER NOT NULL) STRICT;
  INSERT INTO sample VALUES(7,256);
  INSERT INTO sample VALUES(-3,-129);
  INSERT INTO sample VALUES(9223372036854775807,65536);"
test "$(stat -c %s "$database")" = 1024
test "$(tail -c 1 "$database" | od -An -tu1 | tr -d ' ')" = 0
test "$(sqlite -readonly "$database" "SELECT rootpage FROM sqlite_schema WHERE name='sample'; PRAGMA integrity_check;")" = $'2\nok'

statements=(
  "select amount,id from sample where id=7"
  "select id from sample where id=8"
  "select * from sample where id=-3"
  "select amount from sample where id=9223372036854775807"
  "select * from sample"
  "select id,amount from sample order by id desc limit 2"
)
: > "$scratch/native"
for sql in "${statements[@]}"; do
  printf -- '-- %s\n' "$sql" >> "$scratch/native"
  sqlite -readonly "$database" "$sql;" >> "$scratch/native"
done

"$lake" build --wfail +Silmaril.Machine.SqliteVfs.FileView.Admission.Frontend.OrderedChunks.Thms
printf '%s\n' "${statements[@]}" |
  "$lake" env lean -DautoImplicit=false -DwarningAsError=true --run tests/formats/sqlite-split-leaf/SplitLeaf.lean \
    "$database" > "$scratch/lean"
diff -u "$scratch/native" "$scratch/lean"
echo "SQLite 3.54.1 and 511 two-read splits of its 512-byte leaf agree on ${#statements[@]} queries; the missing last byte gives a padded short read"
