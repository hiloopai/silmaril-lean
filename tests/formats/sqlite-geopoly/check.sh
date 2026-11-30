#!/usr/bin/env bash
set -euo pipefail
if [[ $# -gt 1 ]]; then
  echo "Usage: $0 [sqlite3]" >&2
  exit 2
fi
cd "$(dirname "$0")/../../.."
suite=tests/formats/sqlite-geopoly

lake build --wfail +Silmaril.Formats.Sqlite.Geopoly.Thms +Silmaril.Formats.Sqlite.Geopoly.Sql.Defs
for test in Geometry Sql Axioms; do
  lake env lean -DwarningAsError=true -DautoImplicit=false "$suite/$test.lean"
done

if [[ $# -eq 1 ]]; then
  output=$(mktemp)
  trap 'rm -f "$output"' EXIT
  "$1" -init /dev/null -batch -bail -list -separator '|' -nullvalue NULL :memory: \
    < "$suite/probe.sql" > "$output"
  diff -u "$suite/probe.expected" "$output"
  echo "SQLite Geopoly probes passed"
fi
