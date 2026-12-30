#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../.."

lake=${LAKE:-lake}
typed=Silmaril.Semantics.FunctionBag.Spec.Typed.Defs
linked=Silmaril.Elf.Corpus.SqliteLinkedFatalCall
"$lake" build --wfail "+$typed" \
  +Silmaril.Semantics.FunctionBag.Spec.Thms \
  +Silmaril.Compiler.C.PureSpec.Sqlite.Thms \
  +Silmaril.Elf.Corpus.SqliteJulianDay.Bag.Call.Thms \
  +Silmaril.Elf.Corpus.SqliteDiagnosticPredicates.Thms \
  +Silmaril.Elf.Corpus.SqliteDiagnosticB.Thms \
  +Silmaril.Compiler.C.PureSpec.Sqlite.DiagnosticPredicates.Thms \
  "+$linked.Thms" \
  +Silmaril.X86.SqliteGetters.Guarded.Stock35401.Thms

scratch=$(mktemp -d)
trap 'rm -rf "$scratch"' EXIT
mkdir -p "$scratch/SqliteSourceSpec"

wide=0
if [[ -n ${SILMARIL_FIXTURE_ENV:-} && -z ${LEAN_REPLAY_JOBS:-} &&
      ${CHECK_JOBS:-} =~ ^[1-9][0-9]*$ && $CHECK_JOBS -ge 8 ]]; then
  wide=1
fi

"$lake" env bash -euo pipefail -c '
  scratch=$1
  wide=$2
  shift 2
  export LEAN_PATH="$scratch${LEAN_PATH:+:$LEAN_PATH}"
  lean=(lean -DautoImplicit=false -DwarningAsError=true)
  predicates=tools/sqlite-diagnostic-predicates
  source=examples/sqlite-source-spec
  example=examples/sqlite-named-bag

  compile() {
    "${lean[@]}" --root="$1" -o "$scratch/$2.olean" "$1/$2.lean"
  }

  join() {
    local status=0
    wait "$1" || status=$?
    cat "$scratch/$2.out"
    cat "$scratch/$2.err" >&2
    return "$status"
  }

  replay=(bash tools/compiler-explorer/replay-modules.sh --parallel -DautoImplicit=false)

  # The five library replays and both prerequisites read only completed
  # library modules. Join the builds before their consumer, but report
  # the library verdicts after the axiom gate, in the original order.
  if (( wide )); then
    trap "wait" EXIT
    "${replay[@]}" "$@" >"$scratch/library.out" 2>"$scratch/library.err" &
    library=$!
    set --  # Only the three scratch modules remain for the final replay.
    compile "$source" SqliteSourceSpec/Checks >"$scratch/checks.out" 2>"$scratch/checks.err" &
    checks=$!
    compile "$predicates" DiagnosticPredicateResults
    join "$checks" checks
  else
    compile "$predicates" DiagnosticPredicateResults
    compile "$source" SqliteSourceSpec/Checks
  fi
  compile "$example" SqliteNamedBag | tee "$scratch/axioms.log"
  if grep -F "depends on axioms:" "$scratch/axioms.log" | \
      grep -Ev "depends on axioms: \[((propext|Classical\.choice|Quot\.sound)(, )?)+\]$"; then
    exit 1
  fi
  if (( wide )); then
    join "$library" library
  fi
  exec "${replay[@]}" "$@" DiagnosticPredicateResults SqliteSourceSpec.Checks SqliteNamedBag
' replay "$scratch" "$wide" "$typed" "$linked.Evidence" "$linked.Defs" \
  Silmaril.Proofs.Elf.Corpus.SqliteLinkedFatalCall.Execution "$linked.Thms"
