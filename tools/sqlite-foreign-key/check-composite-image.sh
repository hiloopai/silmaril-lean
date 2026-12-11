#!/usr/bin/env bash
# Standalone read-only matrix. All database images stay in memory.
set -euo pipefail
cd "$(dirname "$0")/../.."
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
src=corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c
echo "0c657666d819f261cc4007526ad57e1669de9949df7a8ea847aa284a2bf0ee52  $src" | sha256sum -c -
lake --wfail build +Silmaril.Formats.Sqlite.Schema.CompositeForeignKeyImage.Thms
for default in 0 1; do
  "${CC:-cc}" -O0 -shared -fPIC -DSQLITE_DEFAULT_FOREIGN_KEYS="$default" \
    "$src" -ldl -lpthread -lm -o "$tmp/libsqlite3.so.0"
  LD_LIBRARY_PATH="$tmp${LD_LIBRARY_PATH:+:$LD_LIBRARY_PATH}" \
    python3 -EsB tools/sqlite-foreign-key/composite_image.py "$default"
done
