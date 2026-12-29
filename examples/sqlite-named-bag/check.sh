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

"$lake" env bash -euo pipefail -c '
  scratch=$1
  shift
  export LEAN_PATH="$scratch${LEAN_PATH:+:$LEAN_PATH}"
  lean=(lean -DautoImplicit=false -DwarningAsError=true)
  predicates=tools/sqlite-diagnostic-predicates
  source=examples/sqlite-source-spec
  example=examples/sqlite-named-bag
  "${lean[@]}" --root="$predicates" -o "$scratch/DiagnosticPredicateResults.olean" \
    "$predicates/DiagnosticPredicateResults.lean"
  "${lean[@]}" --root="$source" -o "$scratch/SqliteSourceSpec/Checks.olean" \
    "$source/SqliteSourceSpec/Checks.lean"
  "${lean[@]}" --root="$example" -o "$scratch/SqliteNamedBag.olean" \
    "$example/SqliteNamedBag.lean" | tee "$scratch/axioms.log"
  if grep -F "depends on axioms:" "$scratch/axioms.log" | \
      grep -Ev "depends on axioms: \[((propext|Classical\.choice|Quot\.sound)(, )?)+\]$"; then
    exit 1
  fi
  exec bash tools/compiler-explorer/replay-modules.sh --parallel -DautoImplicit=false "$@"
' replay "$scratch" "$typed" "$linked.Evidence" "$linked.Defs" \
  Silmaril.Proofs.Elf.Corpus.SqliteLinkedFatalCall.Execution "$linked.Thms" \
  DiagnosticPredicateResults SqliteSourceSpec.Checks SqliteNamedBag
