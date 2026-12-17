# Partial equivariance and receipt

[Neel Krishnaswami][notice] proves [`peOkKn` and `givenTakenOk`][run]
at `2d0080c6` in *ssa-v2*. This discharges the extra premise of
[his earlier receipt theorem][earlier]. The two propositions still
include their model and run hypotheses. The refutation of the
original `PEOk` under `PEHyp` still holds.

```lean
module
import Silmaril.SSA.KrishnaswamiPEProved.Thms

open SSA.V2d0080c6.SC.Pool

#check pe_run
#check peOkKn
#check givenTakenOk
```

## What the two theorems say

[`PEOkKn`][known] concerns a finite run beside a script. The initial
known set `D` contains `u` and supports the source tree `c`. The
swap `π` of `u` and `u'` fixes the initial part, thread id and
optional token. The name `u'` is fresh at the endpoint. The original
run is in `sdCut`, and pool actions are safe at **every** state
reachable there. The statement also requires `PEHyp`, a valid
script, start and initial fit.

Krishnaswami constructs an ordinary run with the **same tree**, a
renamed table, script and history, starting at `D ∪ {u'}`. Its final
configuration satisfies `SdMix`. Every fitting move taking from the
pool side at the source endpoint can be matched with the **same
label** and a fitting result. This last conclusion is about `Move`.
It does not assert that the renamed script accepts that label.

[`GivenTakenOk`][given] is a consequence for every stop specification.
Assume `PEHyp` and the stated refinement, support, start, stop, fit
and freshness hypotheses. Suppose a script move after a finite run takes
from the pool and gives `u`. Here `u` is initially known but outside
a set supporting the comparison tree and containing the other
specified supports and id. The conclusion gives a path to the
pre-move endpoint through a pool step that changed an observer-side
lock or thread entry whose **old** part had `u` in its support.
The statement does not specify a particular trace. The full
forward simulation (S3) and `Unif` are outside this result.

## How the run is built

The [mixed table][inv] keeps the pool's entries at their original
keys. Elsewhere it uses the renamed table, except that a key whose
inverse image is on the pool side is left empty. This guard prevents
a retained entry from appearing twice.

| Source module under `SSA.SC.Thread` | Role in Krishnaswami's proof |
| --- | --- |
| [`PoolSidesPEInv`][inv] | Mixed configuration, sides of slots, token and name invariants. |
| [`PoolSidesPEFit`][fit] | Reassemble a fitting whole with support in `D ∪ {u'}`. |
| [`PoolSidesPEStepA`][step-a], [`PoolSidesPEStepB`][step-b], [`PoolSidesPEStep`][step] | Transport table actions and pool steps while maintaining the token invariant. |
| [`PoolSidesPEMove`][move] | Transport an environment move with its label renamed. |
| [`PoolSidesPEProbe`][probe] | Match a move that takes from the pool with its label unchanged. |
| [`PoolSidesPERun`][run] | Induct on finite reachability, then apply the probe and the earlier receipt theorem. |

`PEInv` excludes both swapped names from the pool-side key sets
`PL` and `PT`. Its two token conditions constrain formulas on
tokens for entries on the opposite side. `PENames` records
membership, freshness and support. At the endpoint `pe_run` gives
the specific mixed configuration, a target known set contained in
the source endpoint's set augmented by `u'`, and `PEInv` and
`Known` on the source side.

## Scope and verification

The [source delta][delta] covers `lean/` from
`c44d1a9d3a0624998e63e1219a4112ad1ee31bd5` to its child
`2d0080c609ab86c94ceec0991a2a93b69b488fdf`. It includes eight
added modules and updates to the layout and SC import list.
Their only earlier direct import is `PoolSidesPEGiven`. This edition
is independent of the later forward-chain modules.

Krishnaswami wrote the [161 named declarations][names], including
151 theorems, and the source comments. Silmaril separated headers and
proofs, preserving the eight inline computation rules, the five
`simp` attributes and the public parameter names. Two proof steps
use direct reductions to avoid regenerating equations. In
`PEMove.lbl_new_made`, each case uses reflexivity of inclusion or
inclusion of the empty set. In `PEProbe.env_ok`, the environment
slot is outside the pool side by definition.

Silmaril's [heap client][heap] supplies all nine `PEHyp` fields,
separates the repaired and original obligations on the same model,
and applies `givenTakenOk`. It adapts Krishnaswami's quiet move to
make a third name and obtains an actual renamed run by `pe_run`.
The independent [table client][mixed] checks retention, transport
and the inverse-image guard with a swap of distinct keys.

Run from the Silmaril root with Bash.

```bash
set -eu
m=Silmaril.SSA.KrishnaswamiPEProved.Thms
t=tests/ssa/pe-proved
deps=$(awk '/^import Silmaril\./ {print "+" $2}' "$t"/{Heap,Mixed}.lean | sort -u | xargs)
make check CHECK_TARGETS="$deps +Silmaril.SSA.KrishnaswamiUnifForward.Thms"
node tests/ssa/krishnaswami/check_docs.cjs
lake env lean -DautoImplicit=false -DwarningAsError=true --run \
  tests/ssa/krishnaswami/ClosureAudit.lean 8 KrishnaswamiPEProved
lake env leanchecker --fresh "$m"
(
  tmp=$(mktemp -d)
  trap 'rm -rf "$tmp"' EXIT
  export LEAN_PATH="$tmp${LEAN_PATH:+:$LEAN_PATH}"
  mkdir -p "$tmp/$t"
  for c in Heap Mixed; do
    lake env lean -DautoImplicit=false -DwarningAsError=true -o "$tmp/$t/$c.olean" "$t/$c.lean"
    lake env leanchecker --fresh "tests.ssa.«pe-proved».$c"
  done
  lake env lean -DautoImplicit=false -DwarningAsError=true --run "$t/Audit.lean" --clients
)
```

For the optional offline [source comparison][checker], set
`SSA_SOURCE` to a local Git store containing the two pinned commits,
the changed blobs and the tree of the preceding PE edition at
`eacde6ef`.

```bash
lake env python3 tests/ssa/pe-proved/check_source.py "$SSA_SOURCE"
```

The [checker][checker] verifies the parent, original byte hashes,
unchanged PE dependencies and command inventory. Using Silmaril's
Lean and imports, it compiles unsplit references with the two
proof adaptations above. The [audit][audit] compares universes,
signatures, values, structure data and private and generated
declarations. It checks all 323 adapted source records, 26
additional generated copies and 143 proof forwarders. It checks
transitive owners and axioms alone and with the earlier forward
edition in both import orders. These commands do not rebuild
the original upstream project on its own compiler.

[notice]: ../../../NOTICES/KrishnaswamiSSA/README.md
[earlier]: krishnaswami-pe-known.md
[known]: ../../../Silmaril/SSA/KrishnaswamiPEKnown/Thread/PoolSidesPEKnown/Defs.lean
[given]: ../../../Silmaril/SSA/KrishnaswamiUnifForward/Thread/PoolSidesPE/Defs.lean
[delta]: delta-pe-proved.tsv
[names]: pe-proved-names.tsv
[heap]: ../../../tests/ssa/pe-proved/Heap.lean
[mixed]: ../../../tests/ssa/pe-proved/Mixed.lean
[checker]: ../../../tests/ssa/pe-proved/check_source.py
[audit]: ../../../tests/ssa/pe-proved/Audit.lean
[inv]: ../../../Silmaril/SSA/KrishnaswamiPEProved/Thread/PoolSidesPEInv/Defs.lean
[fit]: ../../../Silmaril/SSA/KrishnaswamiPEProved/Thread/PoolSidesPEFit/Thms.lean
[step-a]: ../../../Silmaril/SSA/KrishnaswamiPEProved/Thread/PoolSidesPEStepA/Thms.lean
[step-b]: ../../../Silmaril/SSA/KrishnaswamiPEProved/Thread/PoolSidesPEStepB/Thms.lean
[step]: ../../../Silmaril/SSA/KrishnaswamiPEProved/Thread/PoolSidesPEStep/Thms.lean
[probe]: ../../../Silmaril/SSA/KrishnaswamiPEProved/Thread/PoolSidesPEProbe/Thms.lean
[move]: ../../../Silmaril/SSA/KrishnaswamiPEProved/Thread/PoolSidesPEMove/Thms.lean
[run]: ../../../Silmaril/SSA/KrishnaswamiPEProved/Thread/PoolSidesPERun/Thms.lean
