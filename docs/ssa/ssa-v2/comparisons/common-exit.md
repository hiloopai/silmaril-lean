# Comparing deterministic threads by one common exit

Two deterministic base programs whose lifts are valid on runs can be
compared by exhibiting **one shared nominal class of the return value
and final owned state**. Under the machine laws below, their lifts
agree on all five pool observations at the original part and reservation.

[**Neel Krishnaswami**][notice], *ssa-v2*, `notes/concurrent/invariant-safety.md`
§7 and `notes/concurrent/refinement.md` §4.5 at
`5681a2c5c2862dfde90b9e54086289850220bc8f`. Krishnaswami defined the
effects, run order and deterministic segment lemmas. The common-exit
theorems and client are new Silmaril work dated 17 December 2026.
The [proof][proof] adapts his observer replay in
`lean/SSA/SC/Thread/DetTotal.lean`. The versioned releases are unchanged.

## Using the rule

Import [`Silmaril.SSA.RunEffects.CommonExit.Thms`][api]. Both
`SSA.Pool.LeRet.of_common_exit` and `SSA.Pool.EquivRet.of_common_exit`
take the following arguments, in order.

| Arguments | Obligations |
| --- | --- |
| `hw hp he hi hs h0` | W1 (support of a join is the union), persistence of every action, machine equivariance, no invention, equivariance of formula semantics and I0 (no step is `some ∅`). Locality gives persistence via `(localAct a).persAct`. |
| `hb hb' hd hd'` | Both base trees are supported by `D`. Each satisfies [`M.Det b {p.1}`][det], which tests every extension by a compatible frame. |
| `hv hv'` | Both `Tree.thrF` lifts satisfy `Pool.ValidRuns` at `D, p` with unrestricted return and empty stop posts. |
| `hx hx'` | [`M.ExitsTo b p.1 z`][exit] and `M.ExitsTo b' p.1 z` for one `z : Res A (X × W)`. Concrete private names can differ. |

`LeRet` gives inclusion from the first lift to the second.
`EquivRet` gives both inclusions. The [order][order] tracks completion,
finite observer reachability, divergence, infinitely many marked moves
and reachable joint deadlock. The rule is for lifted base trees.
Agreement on return values alone or determinism tested only without
frames does not supply its premises.

For the determinacy premises of the typing and equation rules, see
[Krishnaswami’s soundness on runs](krishnaswami-sound-runs.md).

## Why one exit suffices

1. The exit rules out autonomous divergence by determinism. Fault
   freedom and I0 give progress. Apply [`Machine.exit_first`][first]
   to each tree **against itself**, choosing the target's private
   names fresh for the source prefix. No prior comparison is needed.
2. Determinism identifies both completions with `z`.
   `Machine.fits_of_exit` shows the target's completed state fits
   each observer frame reached by the source. Replay the observer
   moves after the target returns, including infinite marked runs.
   Exchanging the trees gives `Machine.AgreeNom`.
3. The [initial bridge][bridge] lifts agreement at `D ∪ supp p`.
   [`Pool.EquivR.forget`][forget] uses validity at `D` to recover
   the requested comparison. The caller need not prove `supp p ⊆ D`.

## Reproduce

The [public client][client] compares reads of cells 0 and 1. Both
store the name 2, outside the reservation `{0, 1}`. It proves the
premises for the concrete heap and prints the axioms of both theorems.

```sh
m=Silmaril.SSA.RunEffects.CommonExit.Thms
lake build --wfail "+$m" +Silmaril.SSA.Refinement.DeterministicPools.Thms \
  +Silmaril.SSA.Refinement.RunOrder.ChildStops.Thms \
  +Silmaril.SSA.Krishnaswami.Std.HeapAlong.Thms +Silmaril.SSA.Krishnaswami.Thread.PsiOp.Thms
lake env lean -DautoImplicit=false -DwarningAsError=true tests/ssa/krishnaswami/CommonExit.lean
make check CHECK_TARGETS="+$m"
lake env leanchecker --fresh "$m"
```

[notice]: ../../../../NOTICES/KrishnaswamiSSA/README.md
[api]: ../../../../Silmaril/SSA/RunEffects/CommonExit/Thms.lean
[proof]: ../../../../Silmaril/Proofs/SSA/RunEffects/CommonExit.lean
[det]: ../../../../Silmaril/SSA/Krishnaswami/Run/Behave/Defs.lean
[exit]: ../../../../Silmaril/SSA/Krishnaswami/Run/Agree/Defs.lean
[order]: ../../../../Silmaril/SSA/KrishnaswamiRunSafety/Thread/PoolLeR/Defs.lean
[first]: ../../../../Silmaril/SSA/Krishnaswami/Thread/DetTotal/Thms.lean
[bridge]: run-cong-choice.md
[forget]: ../../../../Silmaril/SSA/KrishnaswamiOpSpecs/Thread/PoolLeRFrame/Thms.lean
[client]: ../../../../tests/ssa/krishnaswami/CommonExit.lean
