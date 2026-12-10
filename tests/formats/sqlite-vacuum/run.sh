#!/usr/bin/env bash
set -euo pipefail

ROOT=$(cd "$(dirname "$0")/../../.." && pwd)
cd "$ROOT"

scratch=$(mktemp -d)
trap 'rm -rf "$scratch"' EXIT


amalg="$ROOT/corpus/sqlite/upstream/sqlite-amalgamation-3540100"
shell="$scratch/sqlite3"
gcc -O2 -DSQLITE_THREADSAFE=1 -I "$amalg" \
  "$amalg/shell.c" "$amalg/sqlite3.c" -ldl -lm -lpthread -o "$shell"

lean_exe="$ROOT/.lake/build/bin/sqlite_vacuum_lean"
if [[ ! -x "$lean_exe" ]]; then
  echo "missing $lean_exe; run: lake build sqlite_vacuum_lean" >&2
  exit 2
fi

src="$scratch/source.db"
lean_out="$scratch/lean.db"
native_out="$scratch/native.db"

"$shell" "$src" >/dev/null <<'SQL'
PRAGMA page_size=512;
PRAGMA journal_mode=DELETE;
CREATE TABLE t(id INTEGER PRIMARY KEY, n INTEGER, txt TEXT, blob BLOB, r REAL, z);
INSERT INTO t VALUES (1, 7, 'alpha', X'00017F', 1.5, NULL);
INSERT INTO t VALUES (2, -8, 'delete-me', X'FF', -2.25, NULL);
INSERT INTO t VALUES (3, 9223372036854775807, 'nul'||char(0)||'text', X'', 0.0, 'tail');
DELETE FROM t WHERE id = 2;
SQL

observe() {
  local db=$1
  "$shell" -batch -readonly "$db" <<'SQL'
.mode quote
PRAGMA integrity_check;
PRAGMA page_size;
PRAGMA page_count;
PRAGMA auto_vacuum;
PRAGMA freelist_count;
SELECT type,name,tbl_name,rootpage,sql FROM sqlite_schema ORDER BY rowid;
SELECT id, typeof(n), quote(n), typeof(txt), hex(txt), typeof(blob), quote(blob), typeof(r), quote(r), typeof(z), quote(z) FROM t ORDER BY id;
SQL
}

observe_empty_catalog() {
  local db=$1
  "$shell" -batch -readonly "$db" <<'SQL'
.mode quote
PRAGMA integrity_check;
PRAGMA page_size;
PRAGMA page_count;
PRAGMA auto_vacuum;
PRAGMA freelist_count;
SELECT type,name,tbl_name,rootpage,sql FROM sqlite_schema ORDER BY rowid;
SQL
}

observe_overflow() {
  local db=$1
  "$shell" -batch -readonly "$db" <<'SQL'
.mode quote
PRAGMA integrity_check;
PRAGMA page_size;
PRAGMA page_count;
PRAGMA auto_vacuum;
PRAGMA freelist_count;
SELECT type,name,tbl_name,rootpage,sql FROM sqlite_schema ORDER BY rowid;
SELECT id, typeof(blob), hex(blob) FROM t ORDER BY id;
SQL
}

observe_schema_without_roots() {
  local db=$1
  "$shell" -batch -readonly "$db" <<'SQL'
.mode quote
PRAGMA integrity_check;
PRAGMA page_size;
PRAGMA page_count;
PRAGMA auto_vacuum;
PRAGMA freelist_count;
SELECT type,name,tbl_name,sql FROM sqlite_schema ORDER BY name;
SQL
}

observe_signed_rowids() {
  local db=$1
  "$shell" -batch -readonly "$db" <<'SQL'
.mode quote
PRAGMA integrity_check;
PRAGMA page_size;
PRAGMA page_count;
PRAGMA auto_vacuum;
PRAGMA freelist_count;
SELECT type,name,tbl_name,sql FROM sqlite_schema ORDER BY name;
SELECT id, typeof(v), quote(v) FROM t ORDER BY id;
SQL
}

zero="$scratch/zero.db"
: > "$zero"
zero_hash=$(sha256sum "$zero" | awk '{print $1}')
if "$lean_exe" into "$zero" "$scratch/zero-out.db" >"$scratch/zero.out" 2>"$scratch/zero.err"; then
  echo "zero-byte empty source unexpectedly succeeded" >&2
  exit 1
fi
[[ "$zero_hash" == "$(sha256sum "$zero" | awk '{print $1}')" ]] || { echo "zero-byte source refusal mutated source" >&2; exit 1; }
[[ ! -e "$scratch/zero-out.db" ]] || { echo "zero-byte source refusal created destination" >&2; exit 1; }
grep -q "malformed" "$scratch/zero.err"

schemaless="$scratch/schemaless.db"
"$shell" "$schemaless" >/dev/null <<'SQL'
PRAGMA page_size=512;
PRAGMA user_version=1;
SQL
schemaless_hash=$(sha256sum "$schemaless" | awk '{print $1}')
if "$lean_exe" into "$schemaless" "$scratch/schemaless-out.db" >"$scratch/schemaless.out" 2>"$scratch/schemaless.err"; then
  echo "newly initialized schemaless source unexpectedly succeeded" >&2
  exit 1
fi
[[ "$schemaless_hash" == "$(sha256sum "$schemaless" | awk '{print $1}')" ]] || { echo "schemaless source refusal mutated source" >&2; exit 1; }
[[ ! -e "$scratch/schemaless-out.db" ]] || { echo "schemaless source refusal created destination" >&2; exit 1; }
grep -Eq "UTF-8|schema format|unsupported" "$scratch/schemaless.err"

before_hash=$(sha256sum "$src" | awk '{print $1}')
observe "$src" > "$scratch/source-before.obs"
printf 'source_sha256_before=%s\n' "$before_hash" > "$scratch/source-hashes.txt"
"$lean_exe" check "$src" >/dev/null
"$lean_exe" into "$src" "$lean_out" >/dev/null
after_hash=$(sha256sum "$src" | awk '{print $1}')
printf 'source_sha256_after=%s\n' "$after_hash" >> "$scratch/source-hashes.txt"
[[ "$before_hash" == "$after_hash" ]] || { echo "source mutated" >&2; cat "$scratch/source-hashes.txt" >&2; exit 1; }
observe "$src" > "$scratch/source-after.obs"
diff -u "$scratch/source-before.obs" "$scratch/source-after.obs"

"$shell" "$src" "VACUUM INTO '$native_out';"
observe "$native_out" > "$scratch/native.obs"
observe "$lean_out" > "$scratch/lean.obs"
diff -u "$scratch/source-before.obs" "$scratch/native.obs"
diff -u "$scratch/native.obs" "$scratch/lean.obs"
[[ $("$shell" -readonly "$lean_out" "pragma integrity_check") == ok ]]
[[ $("$shell" -readonly "$lean_out" "pragma schema_version") == \
   $("$shell" -readonly "$native_out" "pragma schema_version") ]]
if "$lean_exe" into "$src" "$src-wal"; then exit 1; fi
[[ ! -e "$src-wal" ]]
touch "$scratch/stale.db-journal"
if "$lean_exe" into "$src" "$scratch/stale.db"; then exit 1; fi
[[ ! -e "$scratch/stale.db" ]]

multi_src="$scratch/multipage-source.db"
multi_lean="$scratch/multipage-lean.db"
multi_native="$scratch/multipage-native.db"
"$shell" "$multi_src" >/dev/null <<'SQL'
PRAGMA page_size=512;
PRAGMA journal_mode=DELETE;
CREATE TABLE t(id INTEGER PRIMARY KEY, n INTEGER, txt TEXT, blob BLOB, r REAL, z);
WITH RECURSIVE c(i) AS (VALUES(1) UNION ALL SELECT i+1 FROM c WHERE i < 120)
INSERT INTO t
SELECT i, i * 10, printf('row-%03d-%060d', i, i), CAST(printf('blob-%03d', i) AS BLOB), i * 1.25,
       CASE WHEN i % 10 = 0 THEN NULL ELSE 'z' || i END
FROM c;
SQL
multi_pages=$("$shell" -batch -readonly "$multi_src" 'PRAGMA page_count;')
multi_free=$("$shell" -batch -readonly "$multi_src" 'PRAGMA freelist_count;')
[[ "$multi_pages" -gt 2 ]] || { echo "multi-page rowid fixture did not grow past one table leaf" >&2; exit 1; }
[[ "$multi_free" == "0" ]] || { echo "multi-page rowid fixture unexpectedly has freelist pages" >&2; exit 1; }
"$lean_exe" into "$multi_src" "$multi_lean" >/dev/null
"$shell" "$multi_src" "VACUUM INTO '$multi_native';"
observe "$multi_lean" > "$scratch/multipage-lean.obs"
observe "$multi_native" > "$scratch/multipage-native.obs"
diff -u "$scratch/multipage-native.obs" "$scratch/multipage-lean.obs"

signed_src="$scratch/signed-rowids-source.db"
signed_lean="$scratch/signed-rowids-lean.db"
signed_native="$scratch/signed-rowids-native.db"
"$shell" "$signed_src" >/dev/null <<'SQL'
PRAGMA page_size=512;
CREATE TABLE t(id INTEGER PRIMARY KEY, v TEXT);
INSERT INTO t VALUES (-9223372036854775807 - 1, 'min');
INSERT INTO t VALUES (-1, 'negative');
INSERT INTO t VALUES (0, 'zero');
INSERT INTO t VALUES (9223372036854775807, 'max');
SQL
"$lean_exe" into "$signed_src" "$signed_lean" >/dev/null
"$shell" "$signed_src" "VACUUM INTO '$signed_native';"
observe_signed_rowids "$signed_lean" > "$scratch/signed-rowids-lean.obs"
observe_signed_rowids "$signed_native" > "$scratch/signed-rowids-native.obs"
diff -u "$scratch/signed-rowids-native.obs" "$scratch/signed-rowids-lean.obs"

many_schema_src="$scratch/many-schema-source.db"
many_schema_lean="$scratch/many-schema-lean.db"
many_schema_native="$scratch/many-schema-native.db"
many_schema_sql="$scratch/many-schema.sql"
printf 'PRAGMA page_size=512;\n' > "$many_schema_sql"
for i in $(seq 1 40); do
  printf 'CREATE TABLE t%02d(id INTEGER PRIMARY KEY, v BLOB);\n' "$i" >> "$many_schema_sql"
done
"$shell" "$many_schema_src" < "$many_schema_sql" >/dev/null
python3 - "$many_schema_src" <<'PY'
import sys
b = open(sys.argv[1], 'rb').read()
if len(b) <= 100 or b[100] != 5:
    raise SystemExit('sqlite_schema root is not an interior table page')
PY
"$lean_exe" into "$many_schema_src" "$many_schema_lean" >/dev/null
"$shell" "$many_schema_src" "VACUUM INTO '$many_schema_native';"
observe_schema_without_roots "$many_schema_lean" > "$scratch/many-schema-lean.obs"
observe_schema_without_roots "$many_schema_native" > "$scratch/many-schema-native.obs"
diff -u "$scratch/many-schema-native.obs" "$scratch/many-schema-lean.obs"

long_schema_src="$scratch/long-schema-source.db"
long_schema_lean="$scratch/long-schema-lean.db"
long_schema_native="$scratch/long-schema-native.db"
long_sql='PRAGMA page_size=4096; CREATE TABLE t(id INTEGER PRIMARY KEY'
for i in $(seq 1 120); do
  long_sql="$long_sql, c$i BLOB"
done
long_sql="$long_sql);"
printf '%s\n' "$long_sql" | "$shell" "$long_schema_src" >/dev/null
long_schema_sql_length=$("$shell" -batch -readonly "$long_schema_src" "SELECT length(sql) FROM sqlite_schema WHERE name = 't';")
[[ "$long_schema_sql_length" -gt 978 ]] || { echo "long schema fixture SQL text was too short" >&2; exit 1; }
"$lean_exe" into "$long_schema_src" "$long_schema_lean" >/dev/null
"$shell" "$long_schema_src" "VACUUM INTO '$long_schema_native';"
observe_schema_without_roots "$long_schema_lean" > "$scratch/long-schema-lean.obs"
observe_schema_without_roots "$long_schema_native" > "$scratch/long-schema-native.obs"
diff -u "$scratch/long-schema-native.obs" "$scratch/long-schema-lean.obs"

freelist_src="$scratch/freelist-source.db"
freelist_lean="$scratch/freelist-lean.db"
freelist_native="$scratch/freelist-native.db"
"$shell" "$freelist_src" >/dev/null <<'SQL'
PRAGMA page_size=512;
PRAGMA journal_mode=DELETE;
CREATE TABLE dropped(id INTEGER PRIMARY KEY, x INTEGER);
INSERT INTO dropped VALUES (1, 10);
CREATE TABLE t(id INTEGER PRIMARY KEY, n INTEGER, txt TEXT, blob BLOB, r REAL, z);
INSERT INTO t VALUES (1, 7, 'alpha', X'00017F', 1.5, NULL);
INSERT INTO t VALUES (3, 9223372036854775807, 'live', X'', 0.0, 'tail');
DROP TABLE dropped;
SQL
freelist_source_pages=$("$shell" -batch -readonly "$freelist_src" 'PRAGMA page_count;')
freelist_source_free=$("$shell" -batch -readonly "$freelist_src" 'PRAGMA freelist_count;')
[[ "$freelist_source_pages" -gt 2 ]] || { echo "freelist fixture did not retain extra pages" >&2; exit 1; }
[[ "$freelist_source_free" -gt 0 ]] || { echo "freelist fixture did not expose freelist pages" >&2; exit 1; }
"$lean_exe" into "$freelist_src" "$freelist_lean" >/dev/null
"$shell" "$freelist_src" "VACUUM INTO '$freelist_native';"
observe "$freelist_lean" > "$scratch/freelist-lean.obs"
observe "$freelist_native" > "$scratch/freelist-native.obs"
diff -u "$scratch/freelist-native.obs" "$scratch/freelist-lean.obs"
freelist_lean_pages=$("$shell" -batch -readonly "$freelist_lean" 'PRAGMA page_count;')
freelist_lean_free=$("$shell" -batch -readonly "$freelist_lean" 'PRAGMA freelist_count;')
[[ "$freelist_lean_pages" -lt "$freelist_source_pages" ]] || { echo "Lean freelist fixture was not compacted" >&2; exit 1; }
[[ "$freelist_lean_free" == "0" ]] || { echo "Lean output retained freelist pages" >&2; exit 1; }

overflow_src="$scratch/overflow-source.db"
overflow_lean="$scratch/overflow-lean.db"
overflow_native="$scratch/overflow-native.db"
"$shell" "$overflow_src" >/dev/null <<'SQL'
PRAGMA page_size=512;
PRAGMA journal_mode=DELETE;
CREATE TABLE dropped(id INTEGER PRIMARY KEY, blob BLOB);
INSERT INTO dropped VALUES (1, zeroblob(700));
CREATE TABLE t(id INTEGER PRIMARY KEY, blob BLOB);
INSERT INTO t VALUES (1, zeroblob(543));  -- one exact overflow-content page after the local prefix
INSERT INTO t VALUES (2, zeroblob(982));  -- two overflow pages with a partial final page
INSERT INTO t VALUES (3, zeroblob(1496)); -- multiple overflow pages
DROP TABLE dropped;
SQL
overflow_source_root=$("$shell" -batch -readonly "$overflow_src" "SELECT rootpage FROM sqlite_schema WHERE name = 't';")
overflow_source_pages=$("$shell" -batch -readonly "$overflow_src" 'PRAGMA page_count;')
overflow_source_free=$("$shell" -batch -readonly "$overflow_src" 'PRAGMA freelist_count;')
[[ "$overflow_source_root" -gt 2 ]] || { echo "overflow fixture did not force root remap" >&2; exit 1; }
[[ "$overflow_source_free" -gt 0 ]] || { echo "overflow fixture did not expose freelist pages" >&2; exit 1; }
"$lean_exe" into "$overflow_src" "$overflow_lean" >/dev/null
"$shell" "$overflow_src" "VACUUM INTO '$overflow_native';"
observe_overflow "$overflow_lean" > "$scratch/overflow-lean.obs"
observe_overflow "$overflow_native" > "$scratch/overflow-native.obs"
diff -u "$scratch/overflow-native.obs" "$scratch/overflow-lean.obs"
overflow_lean_pages=$("$shell" -batch -readonly "$overflow_lean" 'PRAGMA page_count;')
overflow_lean_free=$("$shell" -batch -readonly "$overflow_lean" 'PRAGMA freelist_count;')
[[ "$overflow_lean_pages" -lt "$overflow_source_pages" ]] || { echo "Lean overflow fixture was not compacted" >&2; exit 1; }
[[ "$overflow_lean_free" == "0" ]] || { echo "Lean overflow output retained freelist pages" >&2; exit 1; }

empty_catalog_src="$scratch/empty-catalog-source.db"
empty_catalog_lean="$scratch/empty-catalog-lean.db"
empty_catalog_native="$scratch/empty-catalog-native.db"
"$shell" "$empty_catalog_src" >/dev/null <<'SQL'
PRAGMA page_size=512;
CREATE TABLE t(id INTEGER PRIMARY KEY);
DROP TABLE t;
SQL
empty_catalog_pages=$("$shell" -batch -readonly "$empty_catalog_src" 'PRAGMA page_count;')
empty_catalog_free=$("$shell" -batch -readonly "$empty_catalog_src" 'PRAGMA freelist_count;')
[[ "$empty_catalog_pages" -gt 1 ]] || { echo "previously populated empty catalog did not retain a free page" >&2; exit 1; }
[[ "$empty_catalog_free" -gt 0 ]] || { echo "previously populated empty catalog did not expose freelist" >&2; exit 1; }
"$lean_exe" into "$empty_catalog_src" "$empty_catalog_lean" >/dev/null
"$shell" "$empty_catalog_src" "VACUUM INTO '$empty_catalog_native';"
observe_empty_catalog "$empty_catalog_lean" > "$scratch/empty-catalog-lean.obs"
observe_empty_catalog "$empty_catalog_native" > "$scratch/empty-catalog-native.obs"
diff -u "$scratch/empty-catalog-native.obs" "$scratch/empty-catalog-lean.obs"

corrupt_freelist="$scratch/corrupt-freelist.db"
cp "$freelist_src" "$corrupt_freelist"
python3 - "$corrupt_freelist" <<'PY'
import sys
p=sys.argv[1]
b=bytearray(open(p,'rb').read())
b[36:40]=(0).to_bytes(4,'big')
open(p,'wb').write(b)
PY
if "$lean_exe" into "$corrupt_freelist" "$scratch/corrupt-freelist-out.db" >"$scratch/corrupt-freelist.out" 2>"$scratch/corrupt-freelist.err"; then
  echo "corrupt freelist fixture unexpectedly succeeded" >&2
  exit 1
fi
grep -Eq "invalid freelist|every non-schema page" "$scratch/corrupt-freelist.err"

if "$lean_exe" into "$src" "$lean_out" >"$scratch/overwrite.out" 2>"$scratch/overwrite.err"; then
  echo "non-empty destination overwrite unexpectedly succeeded" >&2
  exit 1
fi
grep -q "non-empty" "$scratch/overwrite.err"

empty="$scratch/empty.db"
: > "$empty"
if "$lean_exe" into "$src" "$empty" >"$scratch/empty-no-flag.out" 2>"$scratch/empty-no-flag.err"; then
  echo "empty existing destination without flag unexpectedly succeeded" >&2
  exit 1
fi
grep -q "allow-empty-existing" "$scratch/empty-no-flag.err"
"$lean_exe" into --allow-empty-existing "$src" "$empty" >/dev/null
observe "$empty" > "$scratch/empty.obs"
diff -u "$scratch/native.obs" "$scratch/empty.obs"

empty_link_target="$scratch/empty-link-target.db"
empty_link="$scratch/empty-link.db"
: > "$empty_link_target"
ln -s "$empty_link_target" "$empty_link"
if "$lean_exe" into --allow-empty-existing "$src" "$empty_link" >"$scratch/empty-link.out" 2>"$scratch/empty-link.err"; then
  echo "empty symlink destination unexpectedly succeeded" >&2
  exit 1
fi
grep -q "one-link" "$scratch/empty-link.err"

empty_hard_target="$scratch/empty-hard-target.db"
empty_hard="$scratch/empty-hard.db"
: > "$empty_hard_target"
ln "$empty_hard_target" "$empty_hard"
if "$lean_exe" into --allow-empty-existing "$src" "$empty_hard" >"$scratch/empty-hard.out" 2>"$scratch/empty-hard.err"; then
  echo "empty hardlink destination unexpectedly succeeded" >&2
  exit 1
fi
grep -q "one-link" "$scratch/empty-hard.err"

if "$lean_exe" into "$src" "$src" >"$scratch/alias.out" 2>"$scratch/alias.err"; then
  echo "source/destination alias unexpectedly succeeded" >&2
  exit 1
fi
grep -q "aliases source" "$scratch/alias.err"

ln -s "$src" "$scratch/source-link.db"
if "$lean_exe" into "$src" "$scratch/source-link.db" >"$scratch/symlink-alias.out" 2>"$scratch/symlink-alias.err"; then
  echo "symlink source/destination alias unexpectedly succeeded" >&2
  exit 1
fi
grep -q "aliases source" "$scratch/symlink-alias.err"

if "$lean_exe" in-place "$src" >"$scratch/inplace-refusal.out" 2>"$scratch/inplace-refusal.err"; then
  echo "in-place unexpectedly succeeded in INTO-only deliverable" >&2
  exit 1
fi
grep -q "in-place VACUUM is unsupported" "$scratch/inplace-refusal.err"

unsupported="$scratch/indexed.db"
"$shell" "$unsupported" >/dev/null <<'SQL'
PRAGMA page_size=512;
CREATE TABLE t(id INTEGER PRIMARY KEY, x INTEGER);
CREATE INDEX tx ON t(x);
INSERT INTO t VALUES (1, 1);
SQL
unsupported_hash=$(sha256sum "$unsupported" | awk '{print $1}')
if "$lean_exe" into "$unsupported" "$scratch/indexed-out.db" >"$scratch/indexed.out" 2>"$scratch/indexed.err"; then
  echo "indexed unsupported fixture unexpectedly succeeded" >&2
  exit 1
fi
[[ "$unsupported_hash" == "$(sha256sum "$unsupported" | awk '{print $1}')" ]] || { echo "unsupported INTO failure mutated source" >&2; exit 1; }
grep -q "unsupported catalog object" "$scratch/indexed.err"

autovac="$scratch/autovacuum.db"
"$shell" "$autovac" >/dev/null <<'SQL'
PRAGMA page_size=512;
PRAGMA auto_vacuum=FULL;
CREATE TABLE t(id INTEGER PRIMARY KEY, x INTEGER);
INSERT INTO t VALUES (1, 1);
SQL
if "$lean_exe" into "$autovac" "$scratch/autovacuum-out.db" >"$scratch/autovacuum.out" 2>"$scratch/autovacuum.err"; then
  echo "auto_vacuum unsupported fixture unexpectedly succeeded" >&2
  exit 1
fi
grep -q "auto_vacuum" "$scratch/autovacuum.err"

sidecar="$scratch/sidecar.db"
cp "$src" "$sidecar"
: > "$sidecar-wal"
sidecar_hash=$(sha256sum "$sidecar" | awk '{print $1}')
if "$lean_exe" into "$sidecar" "$scratch/sidecar-out.db" >"$scratch/sidecar.out" 2>"$scratch/sidecar.err"; then
  echo "sidecar unsupported fixture unexpectedly succeeded" >&2
  exit 1
fi
[[ "$sidecar_hash" == "$(sha256sum "$sidecar" | awk '{print $1}')" ]] || { echo "sidecar INTO failure mutated source" >&2; exit 1; }
grep -q "sidecar" "$scratch/sidecar.err"

python3 tests/formats/sqlite-vacuum/deep.py "$shell" "$lean_exe" "$scratch"
python3 tests/formats/sqlite-vacuum/catalog.py "$shell" "$lean_exe" "$scratch"
echo "sqlite-vacuum regression ok"
