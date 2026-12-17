# Constructing a target for the SC backward simulation

[Neel Krishnaswami][notice] gives an entry condition for the transfer of
an infinite marked run in *ssa-v2*, `notes/concurrent/refinement.md`
§4.15, “The fifteenth pass,” at `2e3b0cdc4620ec7283cf76181cbfd911a16b7d46`.
He credits model assistance on the proofs of his statements. This
release adapts his three new modules in `lean/SSA/SC/Thread/`.
Silmaril adds the clients, examples and audits.
The [follow-up at `6807f849`](krishnaswami-liberal-join.md) derives the
entry from a first continuation under explicit preconditions and tests
the proposed liberal merge.

**Given the entry and model hypotheses, a target exists for each admissible
binding list.** The [previous theorem](krishnaswami-lazy-back-ok.md)
selects a list from the run and works for every target related at that
list. Putting the two results together gives a target and its run.

```lean
module
import Silmaril.SSA.KrishnaswamiLazyBackStart.Thms

open SSA.V292a0645.SC.Pool SSA.V2e3b0cdc.SC.Pool

#check BackHyp
#check BackStart.inv
#check BackStart.target
#check back_inf_start
#check lazy_pre_step
#check lazy_pre_move
#check LzThr.cont_start
#check LibJoinOk
```

## What the entry proof gives

In [`BackStart`][defs], `σ` is the source pool just after a round, `x`
is the lazy observer state and `x.env` holds the old threads. The 24
fields describe the empty rest table, outbox, private set, bindings and
parked part, the resource products, fit, knowledge and separation.
In particular, `oldTok` excludes tokens at old private keys from **every**
whole resource fitting the source. `shWait` excludes waiting names from
the support of the displayed tokens, including their formulas.

All three [entry theorems][entry] take `BackStart` and the
[16 model and observer hypotheses](krishnaswami-lazy-back-ok.md#what-remains-conditional)
in `BackHyp`.

| Theorem | Further inputs | Result |
| --- | --- | --- |
| `BackStart.inv` | None | The source invariant `BackInvAt` with empty history. |
| `BackStart.target` | Empty source outbox, `PrAt bs x` | A related target with `Known` and an exact free set. |
| `back_inf_start` | Source `Inf`, empty source outbox and `SafeActs` at every reachable state | A list satisfying `PrAt`, a target as above, and `Inf` at that target. |

Write `U = (bs.map Prod.snd).toFinset`. The target's known names are
`D ∪ U` and its free names are `x.env.free ∪ (U ∖ D)`. The
[construction][body] renames the rest by the predicted bindings, gives
it the source table and moves the source peers alongside the old threads
in the liberal observer. It uses `ValSwap` to recover a heap join after
renaming. The [independent earlier construction](lazy-target.md) uses
different support hypotheses and preserves a particular whole resource.
The author proof here also supplies the source invariant and target
knowledge. It uses the guarded observer at `292a0645` unchanged.

### Why the target can depend on the list

In [`entry` and `separateLists`][examples], a rest thread returns
stand-in 1. Source thread 3 is known but outside the rest's history.
Both `[]` and `[(1, 2)]` satisfy `PrAt`. Only the second requires
2 to be free, so one observer state cannot satisfy both free-set
equations. These examples prove the entry and the separation directly.
`twoTargets` applies the author construction twice **assuming**
`BackHyp`. The example uses the standard heap and action machine, an
inert base observer and an unrestricted continuation predicate. It
makes no reachability or infinite-run claim for this entry.

## Before the first continuation

From `Sum.inl (LzSt.start …)`, [`lazy_pre_step`][pre] preserves the
observer and matches the step beside a resumed liberal observer with
an empty pool. `lazy_pre_move` either matches the move with the same
mark and a growing seen set, or identifies an unmarked continuation.
`LzThr.cont_start` gives the singleton rest thread, its token, product
and support bound. The [clients][clients] also extract the marked
branch and the initial private and binding facts.

For this direction (S5) both lazy guards are already premises of the
source move and can be dropped. Constructing lazy moves (S3) needs
both guards. The notes discuss the stop check and propose tightening
the learned names reported by the base observer. Those arguments
supply no S3 theorem at this pin.

[`LibMg` and `LibJoin`][join] describe two pools merged and renamed
beside the base observer. **`LibJoinOk` is an unproved proposition** at
this pin. It asks for matching steps, moves and preservation of
`AtBot`. A marked move must be matched by a move with the same mark.
The client `joinMarked` takes the proposition as a hypothesis.

The three modules leave open the derivation of all entry conditions
from a real stage, the standard `BackHyp` instance and the remaining
forward simulation. `Inf` means infinitely many marked moves.
The target has `Known` and a fitting pool. A recipient `Start` proof,
autonomous divergence, partial equivariance and full `Unif` are
outside this conclusion.

## Verify the port

The [eight-path delta][delta] from `292a06459da26711d8b4d83684745d756f962404`
also records the changed umbrella, layout and three notes. The
[name map][names] covers ten explicit declarations, three constructors,
41 projections, three recursors and nine generated helpers.

The [compiler audit][audit] compares types, universes, binder kinds,
outer parameter names, definition and projection values and recursor
rules. It checks the six theorem statements, private proof references
and unique owners in both import orders. The comparison renames
constants, drops metadata and maps finite-set union to the nightly's
maximum operation. For `casesOn` and `recOn` each kernel checks
definitional equality to the same typed recursor application.
Proof scripts are checked by regeneration and kernel replay.

Run in Silmaril from the repository root with Bash.

```bash
set -eu
m=Silmaril.SSA.KrishnaswamiLazyBackStart.Thms
t=tests/ssa/lazy-back-start
clients=(tests/ssa/lazy-{seen,back,back13,inv,back-ok,back-start}/{Clients,Examples}.lean)
deps=$(awk '/^import Silmaril\./ {print "+" $2}' "${clients[@]}" | sort -u | xargs)
make check CHECK_TARGETS="+$m $deps"
python3 -B "$t/check_source.py"
lake env lean --run tests/ssa/krishnaswami/ClosureAudit.lean 27 KrishnaswamiLazyBackStart KrishnaswamiLazyBackOk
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

The [offline check][check] uses pinned fingerprints. For a direct
comparison, set `SSA_SOURCE` to a local Git store containing both
revisions and `SSA_LEAN` to the matching Lean 4.34.0 project at
`2e3b0cdc` with its pinned dependencies installed.

```bash
(cd "$SSA_LEAN" && lake --no-cache build +SSA.SC.Thread.PoolLazyBackStart +SSA.SC.Thread.PoolLazyPre +SSA.SC.Thread.PoolLiberalJoin)
python3 -B tests/ssa/lazy-back-start/check_source.py "$SSA_SOURCE" --lean-dir "$SSA_LEAN"
```

This checks 215 source build inputs and the manifest revisions, compares
both compiler exports and [regenerates][generator] the seven split files
and the name map byte for byte, including the 22 private helpers. Add
`--output NEW_DIRECTORY` to save the verified files. The original
project emits linter warnings. The Silmaril checks treat warnings as errors.

[notice]: ../../../NOTICES/KrishnaswamiSSA/README.md
[defs]: ../../../Silmaril/SSA/KrishnaswamiLazyBackStart/Thread/PoolLazyBackStart/Defs.lean
[entry]: ../../../Silmaril/SSA/KrishnaswamiLazyBackStart/Thread/PoolLazyBackStart/Thms.lean
[body]: ../../../Silmaril/Proofs/SSA/KrishnaswamiLazyBackStart/Thread/PoolLazyBackStart.lean
[pre]: ../../../Silmaril/SSA/KrishnaswamiLazyBackStart/Thread/PoolLazyPre/Thms.lean
[join]: ../../../Silmaril/SSA/KrishnaswamiLazyBackStart/Thread/PoolLiberalJoin/Defs.lean
[clients]: ../../../tests/ssa/lazy-back-start/Clients.lean
[examples]: ../../../tests/ssa/lazy-back-start/Examples.lean
[delta]: delta-pool-lazy-back-start.tsv
[names]: pool-lazy-back-start-names.tsv
[audit]: ../../../tests/ssa/lazy-back-start/Audit.lean
[check]: ../../../tests/ssa/lazy-back-start/check_source.py
[generator]: ../../../tests/ssa/lazy-back-start/port.py
