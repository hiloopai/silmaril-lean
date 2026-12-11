#!/usr/bin/env bash
# Linux, CPython 3.11+ dynamically linked to libsqlite3.so.0.
set -euo pipefail
if (( $# > 1 )) || [[ ${1:-} != "" && ${1:-} != --restart-only ]]; then
  echo "usage: $0 [--restart-only]" >&2
  exit 2
fi
cd "$(dirname "$0")/../.."
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
src=corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c
echo "0c657666d819f261cc4007526ad57e1669de9949df7a8ea847aa284a2bf0ee52  $src" | sha256sum -c -

echo "d6c84557261893439b341d2e6c35187ae3ea24fbfd843ad94616f72d89242b8c  ${src%.c}.h" | sha256sum -c -
lake --wfail build +Silmaril.Formats.Sqlite.Schema.DistinctForeignKeyImage.Restart.Thms
if [[ ${1:-} != --restart-only ]]; then
  lake --wfail build +Silmaril.Semantics.SQLite.Relational.ForeignKey.Incremental.Examples \
    +Silmaril.Semantics.SQLite.Relational.ForeignKey.IntegerWrites.Examples \
    +Silmaril.Semantics.SQLite.Relational.ForeignKey.IntegerWrites.Composite.Examples \
    +Silmaril.Semantics.SQLite.Relational.ForeignKey.Savepoint.Examples \
    +Silmaril.Semantics.SQLite.Relational.ForeignKey.IntegerWrites.Distinct.Examples
  lake env lean -DwarningAsError=true tools/sqlite-foreign-key/Vectors.lean > "$tmp/vectors.json"
  lake env lean -DwarningAsError=true tools/sqlite-foreign-key/WriteVectors.lean > "$tmp/writes.json"
  lake --wfail build +Silmaril.Formats.Sqlite.Schema.ForeignKeyImage.Thms \
    +Silmaril.Formats.Sqlite.Schema.DistinctForeignKeyImage.Thms
  lake env lean -DwarningAsError=true tools/sqlite-foreign-key/BoundVectors.lean > "$tmp/bound.json"
fi
for default in 0 1; do
  "${CC:-cc}" -O0 -shared -fPIC -DSQLITE_DEFAULT_FOREIGN_KEYS="$default" \
    "$src" -ldl -lpthread -lm -o "$tmp/libsqlite3.so.0"
  "${CC:-cc}" -Wall -Wextra -Werror -shared -fPIC -I"$(dirname "$src")" \
    tools/sqlite-foreign-key/fk_status.c -L"$tmp" -l:libsqlite3.so.0 -o "$tmp/fk_status.so"
  LD_LIBRARY_PATH="$tmp${LD_LIBRARY_PATH:+:$LD_LIBRARY_PATH}" \
    python3 -EsB tools/sqlite-foreign-key/restart.py "$default" "$tmp/fk_status.so"
  if [[ ${1:-} != --restart-only ]]; then
    LD_LIBRARY_PATH="$tmp${LD_LIBRARY_PATH:+:$LD_LIBRARY_PATH}" \
      python3 -I tools/sqlite-foreign-key/check.py "$tmp/vectors.json" "$default" "$tmp/writes.json" "$tmp/bound.json"
  fi
done
