#!/usr/bin/env bash
# Linux, CPython 3.11+ dynamically linked to libsqlite3.so.0.
set -euo pipefail
cd "$(dirname "$0")/../.."
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
src=corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c
echo "0c657666d819f261cc4007526ad57e1669de9949df7a8ea847aa284a2bf0ee52  $src" | sha256sum -c -
lake --wfail build +Silmaril.Semantics.SQLite.Relational.ForeignKey.Statement.Planned.Examples

lake --wfail build +Silmaril.Semantics.SQLite.Relational.ForeignKey.Incremental.Examples \
  +Silmaril.Semantics.SQLite.Relational.ForeignKey.IntegerWrites.Examples \
  +Silmaril.Semantics.SQLite.Relational.ForeignKey.IntegerWrites.Composite.Examples \
  +Silmaril.Semantics.SQLite.Relational.ForeignKey.IntegerWrites.Composite.Sibling.Examples \
  +Silmaril.Semantics.SQLite.Relational.ForeignKey.IntegerWrites.Composite.Sibling.Candidate.Thms \
  +Silmaril.Semantics.SQLite.Relational.ForeignKey.Savepoint.Examples \
  +Silmaril.Semantics.SQLite.Relational.ForeignKey.IntegerWrites.Distinct.Examples \
  +Silmaril.Semantics.SQLite.Relational.ForeignKey.IntegerWrites.Cascade.Thms
lake env lean -DwarningAsError=true tools/sqlite-foreign-key/Vectors.lean > "$tmp/vectors.json"
lake env lean -DwarningAsError=true tools/sqlite-foreign-key/WriteVectors.lean > "$tmp/writes.json"
for default in 0 1; do
  "${CC:-cc}" -O0 -shared -fPIC -DSQLITE_DEFAULT_FOREIGN_KEYS="$default" \
    "$src" -ldl -lpthread -lm -o "$tmp/libsqlite3.so.0"
  LD_LIBRARY_PATH="$tmp${LD_LIBRARY_PATH:+:$LD_LIBRARY_PATH}" \
    python3 -I tools/sqlite-foreign-key/check.py "$tmp/vectors.json" "$default" "$tmp/writes.json"
done
