#!/usr/bin/env bash
# Run from the repository root. Default uses only the checked-in SQLite sources.
set -euo pipefail
tmp=$(mktemp -d)
# Drain any outstanding worker before cleanup if a foreground command fails.
trap 'wait; rm -rf "$tmp"' EXIT
src=corpus/sqlite/upstream/sqlite-amalgamation-3540100
(cd "$src" && sha256sum -c <<'HASHES'
00c5cba13701f8c02771f147190aca4faacdf6f6b0def48246fc6c2af656e9ee  shell.c
0c657666d819f261cc4007526ad57e1669de9949df7a8ea847aa284a2bf0ee52  sqlite3.c
d6c84557261893439b341d2e6c35187ae3ea24fbfd843ad94616f72d89242b8c  sqlite3.h
HASHES
)
build_selectors() {
  "${LAKE:-lake}" --wfail build +Silmaril.Formats.Sqlite.Sqlar.Logical.Eval
}
# Only full prebuilt checks have the shared imports ready. Overlap the
# strict selector build with cc, never with check.py's Handoff build.
build_pid=
if [[ -n ${SILMARIL_FIXTURE_ENV:-} && $# == 0 ]]; then
  build_selectors > "$tmp/build.log" &
  build_pid=$!
fi
# On wide prebuilds, compile the shell alongside the amalgamation. Keep
# -pthread for both shell compilation and linking, not for sqlite3.c.
shell_pid=
shell=(-DSQLITE_HAVE_ZLIB=1 "$src/shell.c")
if [[ -n $build_pid ]] && [ "${CHECK_JOBS:-1}" -ge 8 ]; then
  cc "${shell[@]}" -pthread -c -o "$tmp/shell.o" &
  shell_pid=$!
fi
cc -c "$src/sqlite3.c" -o "$tmp/sqlite.o"
if [[ -n $shell_pid ]]; then
  wait "$shell_pid"
  shell=("$tmp/shell.o")
fi
cc "${shell[@]}" "$tmp/sqlite.o" -lz -ldl -lm -pthread -o "$tmp/sqlite"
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

catalog() {
  "${LAKE:-lake}" env lean -DwarningAsError=true --run tests/formats/sqlar/Catalog.lean "$tmp/sqlite" "$tmp/catalog.db"
}
selectors() {
  "${LAKE:-lake}" env lean -DautoImplicit=false -DwarningAsError=true --run tests/formats/sqlar/Selectors.lean "$tmp/sqlite"
}

if [[ -z $build_pid ]]; then
  python3 -I tests/formats/sqlar/check.py "${refs[@]}"
  catalog
  build_selectors
  selectors
else
  wait "$build_pid" || { status=$?; cat "$tmp/build.log"; exit "$status"; }
  # The probes share read-only binaries with check.py, not databases.
  # Replay stdout in the original order, even if the probes finish first.
  (
    catalog
    cat "$tmp/build.log"
    selectors
  ) > "$tmp/probes.log" &
  probes_pid=$!
  python3 -I tests/formats/sqlar/check.py "${refs[@]}"
  status=0
  wait "$probes_pid" || status=$?
  cat "$tmp/probes.log"
  exit "$status"
fi
