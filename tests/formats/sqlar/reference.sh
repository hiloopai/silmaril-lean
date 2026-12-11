#!/usr/bin/env bash
# Run from the repository root. Default uses only the checked-in SQLite sources.
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
src=corpus/sqlite/upstream/sqlite-amalgamation-3540100
(cd "$src" && sha256sum -c <<'HASHES'
00c5cba13701f8c02771f147190aca4faacdf6f6b0def48246fc6c2af656e9ee  shell.c
0c657666d819f261cc4007526ad57e1669de9949df7a8ea847aa284a2bf0ee52  sqlite3.c
d6c84557261893439b341d2e6c35187ae3ea24fbfd843ad94616f72d89242b8c  sqlite3.h
HASHES
)
cc -c "$src/sqlite3.c" -o "$tmp/sqlite.o"
cc -DSQLITE_HAVE_ZLIB=1 "$src/shell.c" "$tmp/sqlite.o" -lz -ldl -lm -pthread -o "$tmp/sqlite"
refs=("$tmp/sqlite")
if [[ ${1:-} == --standalone ]]; then
  if [[ -n ${SQLAR_C:-} ]]; then
    cp "$SQLAR_C" "$tmp/sqlar.c"
  else
    curl -fsSL 'https://sqlite.org/sqlar/raw/sqlar.c?ci=4824e7389653a46fb628922182d732cf935a1c82' -o "$tmp/sqlar.c"
  fi
  (cd "$tmp" && echo '2ddd07b069d923bb533498806c32f3bbb21a57bcda64bc443556e664baed4b28  sqlar.c' | sha256sum -c)
  cc -I"$src" "$tmp/sqlar.c" "$tmp/sqlite.o" -lz -ldl -lm -pthread -o "$tmp/sqlar"
  refs+=("$tmp/sqlar")
elif [[ $# != 0 ]]; then
  echo 'expected --standalone or no arguments' >&2
  exit 2
fi
python3 -I tests/formats/sqlar/check.py "${refs[@]}"
"${LAKE:-lake}" env lean -DwarningAsError=true --run tests/formats/sqlar/Catalog.lean "$tmp/sqlite" "$tmp/catalog.db"
"${LAKE:-lake}" --wfail build +Silmaril.Formats.Sqlite.Sqlar.Logical.Eval
"${LAKE:-lake}" env lean -DautoImplicit=false -DwarningAsError=true --run tests/formats/sqlar/Selectors.lean "$tmp/sqlite"
