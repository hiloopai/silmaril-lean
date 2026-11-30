#!/usr/bin/env bash
set -euo pipefail
if [[ $# -gt 1 ]]; then
  echo "Usage: $0 [sqlite3]" >&2
  exit 2
fi
cd "$(dirname "$0")/../../.."
suite=tests/formats/sqlite-geopoly

lake build --wfail +Silmaril.Formats.Sqlite.Geopoly.Polygon.Thms +Silmaril.Formats.Sqlite.Geopoly.Sql.Defs
for test in Geometry Sql Axioms; do
  lake env lean -DwarningAsError=true -DautoImplicit=false "$suite/$test.lean"
done

if [[ $# -eq 1 ]]; then
  tmp=$(mktemp -d)
  trap 'rm -rf "$tmp"' EXIT
  sqlite=("$1" -init /dev/null -batch -bail -list -separator '|' -nullvalue NULL :memory:)
  "${sqlite[@]}" < "$suite/probe.sql" > "$tmp/probe"
  diff -u "$suite/probe.expected" "$tmp/probe"

  status=0
  "${sqlite[@]}" < "$suite/indexed-error.sql" > "$tmp/indexed-out" 2> "$tmp/indexed-err" || status=$?
  test "$status" -eq 1
  test ! -s "$tmp/indexed-out"
  grep -Fxq 'Error near line 3: SQL logic error' "$tmp/indexed-err"
  echo "SQLite Geopoly probes passed"
fi
