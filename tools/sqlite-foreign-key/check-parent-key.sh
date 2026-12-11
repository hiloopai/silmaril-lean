#!/usr/bin/env bash
# Standalone FK parent-key controls. Optional argument saves the common observations.
set -euo pipefail
cd "$(dirname "$0")/../.."
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
src=corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c
echo "0c657666d819f261cc4007526ad57e1669de9949df7a8ea847aa284a2bf0ee52  $src" | sha256sum -c -
lake --wfail build +Silmaril.Semantics.SQLite.Relational.ForeignKey.Resolved.Examples \
  +Silmaril.Semantics.SQLite.Relational.ForeignKey.Resolved.ParentKey.Examples
for default in 0 1; do
  "${CC:-cc}" -O0 -shared -fPIC -DSQLITE_DEFAULT_FOREIGN_KEYS="$default" \
    "$src" -ldl -lpthread -lm -o "$tmp/libsqlite3.so.0"
  LD_LIBRARY_PATH="$tmp${LD_LIBRARY_PATH:+:$LD_LIBRARY_PATH}" \
    python3 -IB tools/sqlite-foreign-key/parent_key.py "$default" > "$tmp/$default.json"
done
cmp "$tmp/0.json" "$tmp/1.json"
python3 -IB - "$tmp/0.json" <<'PY'
from collections import Counter
import json
import sys

with open(sys.argv[1]) as f:
    cases = json.load(f)["cases"]
counts = Counter(case["result"] for case in cases)
print(f"SQLite FK defaults 0 and 1 agreed on {len(cases)} cases: {dict(counts)}")
PY
if [[ $# -gt 0 ]]; then
  cp "$tmp/0.json" "$1"
fi
