#!/usr/bin/env bash
# Generate two real hits. Only the fixed client below determines the theorem.
set -euo pipefail
cd "$(dirname "$0")/../../.."
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT

produce() { (cd tools/ssa-egg && cargo run --quiet --locked -j 4 -- request); }
req=examples/ssa/pure-eq/guarded-request.json
produce < "$req" > "$tmp/renamed.json"
cmp examples/ssa/pure-eq/guarded.json "$tmp/renamed.json"
# A different, also derivable, right endpoint under the same premise.
python3 -I -c '
import json, sys
r = json.load(sys.stdin)
r["nodes"][r["rhs"]]["binary"]["right"] = 0
json.dump(r, sys.stdout)
' < "$req" | produce > "$tmp/guarded.json"

cat > "$tmp/Fresh.lean" <<'LEAN'
module

import Silmaril.SSA.EggDiamond.Thms
import Silmaril.SSA.PureEq.Json.Elab

open Silmaril.SSA EggDiamond PureEqSimulation PureEqSimulation.Example

def fresh : PureEq.Certificate := pure_eq_json% "renamed.json"
def other : PureEq.Certificate := pure_eq_json% "guarded.json"

example {W E : Type} (M : AlgebraicSimulation.Model (signature slots) W E) :
    AlgebraicSimulation.Holds M (graphs admitted) :=
  compare_of_check (c := fresh) (by decide +kernel) M

example : PureEq.check [premise] ⟨goal.lhs, blend (scale b) a⟩ other = true :=
  by decide +kernel

example : PureEq.check [premise] goal other = false := by decide +kernel
example : PureEq.check [⟨b, a⟩] goal fresh = false := by decide +kernel
LEAN
lake env lean -DautoImplicit=false -DwarningAsError=true "$tmp/Fresh.lean"
