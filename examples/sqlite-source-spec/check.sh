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
trap 'wait; rm -r "$scratch"' EXIT
mkdir -p "$scratch/SqliteSourceSpec"

compile_fixture() {
  "$lake" env lean -DwarningAsError=true -DautoImplicit=false --root="$example" \
    -o "$scratch/SqliteSourceSpec/$1.olean" "$example/SqliteSourceSpec/$1.lean"
}

replay() {
  "$lake" env bash -euc '
    export LEAN_PATH="$1${LEAN_PATH:+:$LEAN_PATH}"
    shift
    exec bash tools/compiler-explorer/replay-modules.sh --parallel "$@"
  ' replay "$scratch" "$@"
}

pure=(
  Silmaril.Compiler.C.PureSpec.Defs
  Silmaril.Proofs.Compiler.C.PureSpec.Basic
  Silmaril.Compiler.C.PureSpec.Thms
  Silmaril.Compiler.C.PureSpec.Sqlite.Generated
  Silmaril.Proofs.Compiler.C.PureSpec.Sqlite
  Silmaril.Compiler.C.PureSpec.Sqlite.Thms
)
remaining=(
  Silmaril.Semantics.FunctionBag.Spec.Defs
  Silmaril.Proofs.Semantics.FunctionBag.Spec
  Silmaril.Semantics.FunctionBag.Spec.Thms
  SqliteSourceSpec.Checks
  SqliteSourceSpec.Negative
)

join() {
  local status=0
  wait "$1" || status=$?
  cat "$scratch/$2.out"
  cat "$scratch/$2.err" >&2
  return "$status"
}

# On wide prebuilt checks the six PureSpec replays and two fixture builds
# read only completed library modules. Stay within the eight-process wave,
# and publish diagnostics in the original order before replaying the fixtures.
if [[ ${1:-} == --lean && -n ${SILMARIL_FIXTURE_ENV:-} && -z ${LEAN_REPLAY_JOBS:-} &&
      ${CHECK_JOBS:-} =~ ^[1-9][0-9]*$ && $CHECK_JOBS -ge 8 ]]; then
  replay "${pure[@]}" >"$scratch/pure.out" 2>"$scratch/pure.err" &
  pure_pid=$!
  compile_fixture Negative >"$scratch/negative.out" 2>"$scratch/negative.err" &
  negative_pid=$!
  compile_fixture Checks
  join "$negative_pid" negative
  join "$pure_pid" pure
  replay "${remaining[@]}"
else
  compile_fixture Checks
  compile_fixture Negative
  replay "${pure[@]}" "${remaining[@]}"
fi
