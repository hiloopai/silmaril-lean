#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../.."

example=examples/sqlite-source-spec
lake=${LAKE:-lake}
targets=(
  +Silmaril.Compiler.C.PureSpec.Sqlite.Thms
  +Silmaril.Semantics.FunctionBag.Spec.Thms
  +Silmaril.Elf.Corpus.SqliteJulianDay.Bag.Call.Thms
)
case "${1:-}" in
  '')
    python3 -I "$example/generate.py" --clang "${CLANG:-clang-19}"
    python3 -B "$example/test_generate.py" --clang "${CLANG:-clang-19}"
    "$lake" build --wfail "${targets[@]}"
    ;;
  --lean) ;; # make check has already built the needed modules.
  *) echo "usage: $0 [--lean]" >&2; exit 2 ;;
esac

scratch=$(mktemp -d)
trap 'rm -r "$scratch"' EXIT
mkdir -p "$scratch/SqliteSourceSpec"
for example_module in Checks Negative; do
  "$lake" env lean -DwarningAsError=true -DautoImplicit=false --root="$example" \
    -o "$scratch/SqliteSourceSpec/$example_module.olean" "$example/SqliteSourceSpec/$example_module.lean"
done

"$lake" env bash -euc '
  export LEAN_PATH="$1${LEAN_PATH:+:$LEAN_PATH}"
  shift
  exec bash tools/compiler-explorer/replay-modules.sh --parallel "$@"
' replay "$scratch" \
  Silmaril.Compiler.C.PureSpec.Defs \
  Silmaril.Proofs.Compiler.C.PureSpec.Basic \
  Silmaril.Compiler.C.PureSpec.Thms \
  Silmaril.Compiler.C.PureSpec.Sqlite.Generated \
  Silmaril.Proofs.Compiler.C.PureSpec.Sqlite \
  Silmaril.Compiler.C.PureSpec.Sqlite.Thms \
  Silmaril.Semantics.FunctionBag.Spec.Defs \
  Silmaril.Proofs.Semantics.FunctionBag.Spec \
  Silmaril.Semantics.FunctionBag.Spec.Thms \
  SqliteSourceSpec.Checks \
  SqliteSourceSpec.Negative
