#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../.."

example=examples/sqlite-source-spec
lake=${LAKE:-lake}
source_module=Silmaril.Compiler.C.PureSpec.Sqlite.Timeout
if [[ $# -eq 1 && $1 == --lean ]]; then
  : # The requisite Lake targets were built by make check.
elif [[ ( $# -eq 2 || ( $# -eq 4 && $3 == --out ) ) && $1 == --matrix ]]; then
  python3 -B "$example/generate_timeout.py"
  LAKE="$lake" python3 -IB tools/sqlite-canonical-pure/replay.py "$@"
  "$lake" build --wfail "+$source_module.Thms"
else
  echo "usage: $0 --matrix <matrix root> [--out <receipt evidence>] | --lean" >&2
  exit 2
fi

scratch=$(mktemp -d)
trap 'rm -r "$scratch"' EXIT
mkdir -p "$scratch/SqliteSourceSpec"
"$lake" env lean -DwarningAsError=true -DautoImplicit=false --root="$example" \
  -o "$scratch/SqliteSourceSpec/Timeout.olean" "$example/SqliteSourceSpec/Timeout.lean"

"$lake" env bash -euc '
  export LEAN_PATH="$1${LEAN_PATH:+:$LEAN_PATH}"
  shift
  exec bash tools/compiler-explorer/replay-modules.sh --parallel "$@"
' replay "$scratch" \
  Silmaril.Compiler.C.PureSpec.Defs \
  "$source_module.Defs" \
  "$source_module.Generated" \
  Silmaril.Proofs.Compiler.C.PureSpec.Timeout \
  "$source_module.Thms" \
  SqliteSourceSpec.Timeout
