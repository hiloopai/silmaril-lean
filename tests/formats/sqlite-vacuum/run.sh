#!/usr/bin/env bash
set -euo pipefail

ROOT=$(cd "$(dirname "$0")/../../.." && pwd)
cd "$ROOT"

scratch=${TMPDIR:-/tmp}/silmaril-sqlite-vacuum-$$
trap 'rm -rf "$scratch"' EXIT
mkdir -p "$scratch"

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
SELECT id, typeof(n), quote(n), typeof(txt), quote(txt), typeof(blob), quote(blob), typeof(r), quote(r), typeof(z), quote(z) FROM t ORDER BY id;
SQL
}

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
freelist_inplace="$scratch/freelist-inplace.db"
cp "$freelist_src" "$freelist_inplace"
freelist_inplace_before=$(sha256sum "$freelist_inplace" | awk '{print $1}')
"$lean_exe" in-place "$freelist_inplace" >/dev/null
freelist_inplace_after=$(sha256sum "$freelist_inplace" | awk '{print $1}')
printf 'freelist_inplace_sha256_before=%s\nfreelist_inplace_sha256_after=%s\n' \
  "$freelist_inplace_before" "$freelist_inplace_after" >> "$scratch/source-hashes.txt"
[[ "$freelist_inplace_before" != "$freelist_inplace_after" ]] || { echo "Lean in-place freelist fixture was not compacted" >&2; cat "$scratch/source-hashes.txt" >&2; exit 1; }
observe "$freelist_inplace" > "$scratch/freelist-inplace.obs"
diff -u "$scratch/freelist-native.obs" "$scratch/freelist-inplace.obs"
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

"$shell" "$src" "VACUUM INTO '$native_out';"

observe "$native_out" > "$scratch/native.obs"
observe "$lean_out" > "$scratch/lean.obs"
diff -u "$scratch/source-before.obs" "$scratch/native.obs"
diff -u "$scratch/native.obs" "$scratch/lean.obs"

lean_inplace="$scratch/lean-inplace.db"
native_inplace="$scratch/native-inplace.db"
cp "$src" "$lean_inplace"
cp "$src" "$native_inplace"
lean_inplace_before=$(sha256sum "$lean_inplace" | awk '{print $1}')
native_inplace_before=$(sha256sum "$native_inplace" | awk '{print $1}')
"$lean_exe" in-place "$lean_inplace" >/dev/null
"$shell" "$native_inplace" "VACUUM;"
lean_inplace_after=$(sha256sum "$lean_inplace" | awk '{print $1}')
native_inplace_after=$(sha256sum "$native_inplace" | awk '{print $1}')
printf 'lean_inplace_sha256_before=%s\nlean_inplace_sha256_after=%s\nnative_inplace_sha256_before=%s\nnative_inplace_sha256_after=%s\n' \
  "$lean_inplace_before" "$lean_inplace_after" "$native_inplace_before" "$native_inplace_after" >> "$scratch/source-hashes.txt"
[[ "$lean_inplace_before" != "$lean_inplace_after" ]] || { echo "Lean in-place fixture was not compacted" >&2; cat "$scratch/source-hashes.txt" >&2; exit 1; }
[[ "$native_inplace_before" != "$native_inplace_after" ]] || { echo "native in-place fixture was not compacted" >&2; cat "$scratch/source-hashes.txt" >&2; exit 1; }
observe "$lean_inplace" > "$scratch/lean-inplace.obs"
observe "$native_inplace" > "$scratch/native-inplace.obs"
diff -u "$scratch/source-before.obs" "$scratch/native-inplace.obs"
diff -u "$scratch/native-inplace.obs" "$scratch/lean-inplace.obs"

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

missing="$scratch/missing.db"
if "$lean_exe" in-place "$missing" >"$scratch/inplace-missing.out" 2>"$scratch/inplace-missing.err"; then
  echo "in-place missing source unexpectedly succeeded" >&2
  exit 1
fi
grep -q "source database does not exist" "$scratch/inplace-missing.err"

stage_blocked="$scratch/stage-blocked.db"
cp "$src" "$stage_blocked"
stage_blocked_hash=$(sha256sum "$stage_blocked" | awk '{print $1}')
printf 'already staged' > "$stage_blocked.sqlite-lean-stage"
if "$lean_exe" in-place "$stage_blocked" >"$scratch/stage-blocked.out" 2>"$scratch/stage-blocked.err"; then
  echo "in-place with preexisting stage unexpectedly succeeded" >&2
  exit 1
fi
[[ "$stage_blocked_hash" == "$(sha256sum "$stage_blocked" | awk '{print $1}')" ]] || { echo "preexisting-stage failure mutated source" >&2; exit 1; }
grep -Eq "already exists|File exists|EEXIST|exists" "$scratch/stage-blocked.err"

symlink_source="$scratch/symlink-source.db"
ln -s "$src" "$symlink_source"
src_before_symlink_inplace=$(sha256sum "$src" | awk '{print $1}')
if "$lean_exe" in-place "$symlink_source" >"$scratch/inplace-symlink.out" 2>"$scratch/inplace-symlink.err"; then
  echo "in-place symlink source unexpectedly succeeded" >&2
  exit 1
fi
[[ "$src_before_symlink_inplace" == "$(sha256sum "$src" | awk '{print $1}')" ]] || { echo "symlink-source failure mutated target" >&2; exit 1; }
grep -q "regular database file with one link" "$scratch/inplace-symlink.err"

hardlink_source="$scratch/hardlink-source.db"
ln "$src" "$hardlink_source"
src_before_hardlink_inplace=$(sha256sum "$src" | awk '{print $1}')
if "$lean_exe" in-place "$hardlink_source" >"$scratch/inplace-hardlink.out" 2>"$scratch/inplace-hardlink.err"; then
  echo "in-place hardlink source unexpectedly succeeded" >&2
  exit 1
fi
[[ "$src_before_hardlink_inplace" == "$(sha256sum "$src" | awk '{print $1}')" ]] || { echo "hardlink-source failure mutated peer" >&2; exit 1; }
grep -q "regular database file with one link" "$scratch/inplace-hardlink.err"
rm "$hardlink_source"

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
grep -q "only ordinary tables" "$scratch/indexed.err"
if "$lean_exe" in-place "$unsupported" >"$scratch/indexed-inplace.out" 2>"$scratch/indexed-inplace.err"; then
  echo "indexed unsupported in-place fixture unexpectedly succeeded" >&2
  exit 1
fi
[[ "$unsupported_hash" == "$(sha256sum "$unsupported" | awk '{print $1}')" ]] || { echo "unsupported in-place failure mutated source" >&2; exit 1; }
grep -q "only ordinary tables" "$scratch/indexed-inplace.err"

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
grep -q "sidecar" "$scratch/sidecar.err"
if "$lean_exe" in-place "$sidecar" >"$scratch/sidecar-inplace.out" 2>"$scratch/sidecar-inplace.err"; then
  echo "sidecar in-place fixture unexpectedly succeeded" >&2
  exit 1
fi
[[ "$sidecar_hash" == "$(sha256sum "$sidecar" | awk '{print $1}')" ]] || { echo "sidecar in-place failure mutated source" >&2; exit 1; }
grep -q "sidecar" "$scratch/sidecar-inplace.err"

echo "sqlite-vacuum regression ok"
