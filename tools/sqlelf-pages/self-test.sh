#!/usr/bin/env bash
# The explorer's SQLELF tables are derived from the checked theorems and the Lean projection, and
# nothing else (tools/sqlelf-pages): one generation into a temporary directory, verified, then the
# outcome fixtures, statements the reader must reject, and edits --verify must reject
# (`sqlelf-pages --self-test`).
set -euo pipefail
cd "$(dirname "$0")/../.."
out=$(mktemp -d); trap 'rm -rf "$out"' EXIT
run=(lake env)
if [[ -n ${SILMARIL_FIXTURE_ENV:-} ]]; then run=(python3 -IS tools/fixture-env.py); fi
"${run[@]}" .lake/build/bin/sqlelf-pages --self-test "$out"
