# SC stage entry, pool steps and live runs

[Neel Krishnaswami][notice] proves how a first continuation supplies the
backward simulation's entry condition and how a **pool step** passes
through a liberal observer to a merged pool. The latter theorem uses
a stronger relation. The general **observer move** remains open in
Lean, and the author gives a counterexample to the initial proposal
in the notes.

This release adapts *ssa-v2* through
`6807f84994b3fcea242231f64cc8f6ebc6d1246e` and includes
`dd41cec8a03d018d53a21f7d05d5f870e5e3cc3f`. See
`notes/concurrent/refinement.md` §4.15, the additions to the fifteenth
pass, the design for `divAt` and the test of (S5). Krishnaswami credits
model assistance on his proofs and the analysis of the failed case.
Silmaril adds the [invariant comparison][comparison], clients and audits.

```lean
module
import Silmaril.SSA.KrishnaswamiLiberalJoin.Thms

open SSA.V6807f849.SC.Pool

#check PreStart.backStart
#check BackStart.target_ok
#check back_inf_start
#check Comparison.invariant_iff
#check libJoin_atBot
#check libJoinX_step
#check SSA.V6807f849.Sys.live_inf_seq
```

## From a continuation to a specific target

The [previous entry proof](krishnaswami-lazy-back-start.md) transfers a
run with infinitely many marked moves. It needs `BackHyp`, `BackStart`,
an empty source outbox and safe actions throughout the reachable states.

- [`PreStart.backStart`][pre] derives the 24 entry facts from
  `BackHyp`, 13 [preconditions][before] and a first continuation.
  Supply a fitting whole resource before, the thread and pool moves
  with the same label, fit afterwards, freshness of the made names
  against the known names and heap support, and knowledge afterwards.
  The new known set is `D ∪ N ∪ supp z₀.1`. The [client][clients]
  uses an actual system move to establish knowledge afterwards.
- [`BackStart.target_ok`][target] takes `BackHyp`, `BackStart`, an
  empty source outbox and an admissible list `bs`. It also requires
  **no running source thread to have a result in the old outbox**.
  The target pool is exactly `(bdPerm bs • x.pool).withTbl σ.toTbl`.
  The liberal state comes with the target relation, knowledge, the
  exact free-set equation and [`LibOk`][libok].
- [`runAtRenamedRest`][clients] combines this construction with
  `back_inf`. The selected list, target relation, free set, `LibOk`
  and marked run all refer to the same target.

`LibOk` records the liberal resource product, restrictions on old
entries and outboxes, and separation of permanent names and a support
from free stand-ins. The two entry results leave the caller responsible
for proving `PreStart` along the preceding run. They supply neither
a recipient `Start` nor full `Unif`.

### Which invariant to use

The [guarded observer](krishnaswami-lazy-back-ok.md#which-observer-moves-survive),
`BackHyp`, `LzBackT` and `BackStart` keep their earlier owners.
Both the learned-name and stop checks still apply when constructing
lazy moves (S3). The pre-continuation direction of (S5) can drop them.

The new [`BackInv`][invariant] has 47 fields. Three earlier projections
are now [theorems][derived]. `seenG` and `seenEnv` follow from
`libFix`. **`seenD` takes an extra proof that `D` supports the lazy
state.** Silmaril's `Comparison.invariant_iff` proves the exact law

```text
earlier BackInv ↔ revised BackInv ∧ x.seen ⊆ D
```

Use `Comparison.invariant_iff_of_support` when that support is
available. Write `SSA.V6807f849.SC.Pool.BackStart.inv H h` to select
the new invariant explicitly. The shared type of `h` has an earlier
method of the same name.

The [standard heap clients][examples] use the independent
[model law proof](standard-lazy-back.md) and a concrete entry with
two threads. `twoStandardTargets` discharges the model and outbox
hypotheses and produces two distinct liberal states for the two
specified pools. `unsupported` forgets all known names at that entry.
The revised invariant still holds, while the earlier invariant and
`Known` both fail. This altered state makes no claim about reachability.

## The boundary of the liberal merge

[`LibJoin` and `LibJoinOk`][join] retain their original meanings.
The [new theorems][step] prove the following.

| Case | Premises and result |
| --- | --- |
| A thread at bottom | `libJoin_atBot` transfers `AtBot` from `LibJoin` alone. |
| A pool step | `libJoinX_step` assumes `W1`, machine equivariance and no invention of names, formula equivariance, a named base observer, and `LibJoinX`. It matches one step and preserves the stronger relation at a possibly different permutation. |
| An already available transition beside the base observer | `transfer_step` and `transfer_move` rename it under their support and equivariance assumptions. `transfer_move` preserves the mark. |

[`LibJoinX`][strong] adds `freeX` and `privIds`. A support for both
pools and the base state must lie inside the source known set, include
the permanent names and avoid the free names. Old private keys must
avoid the source threads and outbox. In particular, `transfer_move`
requires a move beside the base observer to begin with. It cannot
supply the missing move from the liberal observer.

In `lean/SSA/SC/Thread/PoolLiberalJoinOk.lean` and §4.15, Krishnaswami
describes the problem with an inherited stop. The old observer hides a
private handle. The stop of a thread with no table entry drops its run
token and that handle. After stripping, the outer pool sees only the
run token disappear. In the merged pool the handle is visible, so the
resource equation for `EAct.gone` fails. The author reports that even
the two extra clauses hold there. **This argument and the proposed
repairs are by hand at this pin.** It gives no Lean refutation or
reachability witness from `LibSt.start`, nor a counterexample to
uniformity. There is no theorem covering all liberal moves.

Silmaril separately [formalizes the inherited stop
counterexample](liberal-join-counterexample.md) on the standard heap.

## Counting steps

In `lean/SSA/Generic/Machine/Run/SysLive.lean`, [`live S`][live]
keeps the steps and bottom states and also allows each step as a
marked move. Finite reachability agrees in both directions. The
[client `live_iff`][clients] characterizes live infinitude by one
path with arbitrarily late steps or marked moves. The [one-state
loop][examples] has live infinitude and no marked moves in the
original system.

The notes design a stage that would use this distinction for divergence.
At this pin the SC backward theorem still uses the fixed false predicate
for marking liberal thread moves and ordinary `Inf`. The generalization
to arbitrary markings, autonomous divergence and the complete stage
remain proposals.

The [next edition](krishnaswami-unif-counting.md) proves the conditional
backward simulation with pool steps counted and a marking parameter.

## Source coverage and reproduction

The [digest table][delta] covers 28 paths relative to
`2e3b0cdc4620ec7283cf76181cbfd911a16b7d46`. It records the
intermediate and final bytes for both umbrellas, the layout, three
notes and 22 Lean topics. Five unchanged dependent topics also need
the new invariant. One topic, `PoolLiberalJoin`, changes only its
comment and keeps its earlier header.

- At `dd41cec8`, `PoolLazyPreStart`, the stronger target and the
  93 public helpers in `PoolLazyBackShared` are present. The notes
  discuss the stage and counting steps. `BackInv` still has 50 fields.
- At `6807f849`, `SysLive` and `PoolLiberalJoinOk` are added and
  the invariant changes throughout the backward proofs. Comparing
  the two source compiler exports under common names finds **no
  disappearing public name**. Of the 289 intermediate entries, 48
  records change, all under `BackInv`. They include the three
  projections that become theorems. The two new modules add 78 entries.

The [intermediate name table][mid-names] selects the earlier invariant
and its dependents. Three new statements at `dd41cec8` have distinct
spellings under `SSA.Vdd41cec8.SC.Pool`.

- `BackInv.fix_own` describes the two tables after the permutation.
- `BackInv.park_sub` locates the parked resources in the product.
- `target_supports` bounds the names of the target and its observer part.

These take `SSA.V292a0645.SC.Pool.BackInv`. Silmaril proves the
earlier types by forgetting fields via `Comparison.invariant_iff`.
The intermediate check compares **all 289 mapped entries** with the
compiler export at that pin, including the three transported statements.

The [final name table][names] contains 259 explicit declarations, including
51 with earlier owners. The six new structures also contribute six
constructors, 78 projections, six recursors and 18 generated helpers.
The earlier tables linked from the two preceding guides cover the
generated names of shared types.

The [compiler comparison][audit] checks all 367 types, data values,
recursor rules and 15 auxiliary declarations. It compares the 183
author theorem statements and checks their references to hidden
implementations, along with Silmaril's split comparison theorem.
It renames constants, erases metadata, adapts finite-set union and
intersection and contracts the eta-expanded domain proof of
`FMap.pick`. Both kernels check the structure eliminators against
a common typed recursor expression. Two split statements use
separately generated pattern matches whose types are checked for
definitional equality. Proof scripts undergo regeneration and
separate kernel replay.

Run from the Silmaril root with Bash. The order builds the earlier
entry example before the new client that imports it.

```bash
set -eu
m=Silmaril.SSA.KrishnaswamiLiberalJoin.Thms
t=tests/ssa/liberal-join
clients=(tests/ssa/lazy-{seen,back,back13,inv,back-ok,back-start}/{Clients,Examples}.lean
         tests/ssa/standard-lazy-back/Clients.lean "$t"/{Clients,Examples}.lean)
deps=$(awk '/^import Silmaril\./ {print "+" $2}' "${clients[@]}" | sort -u | xargs)
make check CHECK_TARGETS="+$m $deps"
python3 -B "$t/check_source.py"
lake env lean --run tests/ssa/krishnaswami/ClosureAudit.lean 26 KrishnaswamiLiberalJoin
lake env leanchecker --fresh "$m"
(
  tmp=$(mktemp -d)
  trap 'rm -rf "$tmp"' EXIT
  export LEAN_PATH="$tmp${LEAN_PATH:+:$LEAN_PATH}"
  for f in "${clients[@]}"; do
    mkdir -p "$tmp/$(dirname "$f")"
    lake env lean -DautoImplicit=false -DwarningAsError=true -o "$tmp/${f%.lean}.olean" "$f"
  done
  lake env lean -DautoImplicit=false -DwarningAsError=true --run "$t/Replay.lean"
)
node tests/ssa/krishnaswami/check_docs.cjs
```

The [offline check][check] uses pinned fingerprints. For direct source
comparison set `SSA_SOURCE` to a local Git store with all three pins,
`SSA_MID` to the built Lean 4.34.0 project at `dd41cec8` and
`SSA_LEAN` to the one at `6807f849`, each with its pinned dependencies.

```bash
(cd "$SSA_MID" && lake --no-cache build +SSA.SC.Thread.PoolLazyPreStart +SSA.SC.Thread.PoolLiberalJoin)
(cd "$SSA_LEAN" && lake --no-cache build +SSA.SC.Thread.PoolLazyPreStart +SSA.SC.Thread.PoolLiberalJoinOk +SSA.Generic.Machine.Run.SysLive)
python3 -B tests/ssa/liberal-join/check_source.py "$SSA_SOURCE" --lean-dir "$SSA_LEAN" --mid-lean-dir "$SSA_MID"
```

The checker compares the source compiler exports, 217 and 221 build
inputs respectively, and checks manifest revisions. It [regenerates][adapter]
59 split files and both name tables, including 363 private helpers.
Add `--output NEW_DIRECTORY` to save the verified regeneration. The
original builds emit linter warnings. Silmaril treats warnings as errors.

[notice]: ../../../NOTICES/KrishnaswamiSSA/README.md
[comparison]: ../../../Silmaril/SSA/KrishnaswamiLiberalJoin/Thms.lean
[pre]: ../../../Silmaril/SSA/KrishnaswamiLiberalJoin/Thread/PoolLazyPreStart/Thms.lean
[before]: ../../../Silmaril/SSA/KrishnaswamiLiberalJoin/Thread/PoolLazyPreStart/Defs.lean
[target]: ../../../Silmaril/SSA/KrishnaswamiLiberalJoin/Thread/PoolLazyBackStart/Thms.lean
[libok]: ../../../Silmaril/SSA/KrishnaswamiLiberalJoin/Thread/PoolLazyBackStart/Defs.lean
[invariant]: ../../../Silmaril/SSA/KrishnaswamiLiberalJoin/Thread/PoolLazyBack/Defs.lean
[derived]: ../../../Silmaril/SSA/KrishnaswamiLiberalJoin/Thread/PoolLazyBack/Thms.lean
[join]: ../../../Silmaril/SSA/KrishnaswamiLazyBackStart/Thread/PoolLiberalJoin/Defs.lean
[strong]: ../../../Silmaril/SSA/KrishnaswamiLiberalJoin/Thread/PoolLiberalJoinOk/Defs.lean
[step]: ../../../Silmaril/SSA/KrishnaswamiLiberalJoin/Thread/PoolLiberalJoinOk/Thms.lean
[live]: ../../../Silmaril/SSA/KrishnaswamiLiberalJoin/Run/SysLive/Thms.lean
[clients]: ../../../tests/ssa/liberal-join/Clients.lean
[examples]: ../../../tests/ssa/liberal-join/Examples.lean
[delta]: delta-liberal-join.tsv
[mid-names]: liberal-join-dd41cec8-names.tsv
[names]: liberal-join-names.tsv
[audit]: ../../../tests/ssa/liberal-join/Audit.lean
[adapter]: ../../../tests/ssa/liberal-join/port.py
[check]: ../../../tests/ssa/liberal-join/check_source.py
