# Refining a continuation after a run-valid prefix

**Neel Krishnaswami** proves that `c ; d ≤ c ; d'` in the SC order on
runs when `c` is run-valid and the two continuations are ordered at
the results and resources allowed by its postcondition. **Neither the
return postcondition nor the stop postcondition has to grow with the
set of known names.** Children of `c` may still be running at the return.

Krishnaswami proposed these rules in *ssa-v2*,
`notes/concurrent/refinement.md` §4.15, stage 2, row 1, at
`212a869c4e9041f8e76f2ae708ad5dfabe25f039`. He supplied the [Lean
proofs][proof] at `952b94c28e596adacb74fd2256af33d816556940`.
Silmaril adapted the module layout and names and wrote the client
on 2026-12-17. See the [attribution notice][notice].

## Which results must be compared?

Import [`Silmaril.SSA.RunCong.Bind.Thms`][small].
The [three rules][rules] live in `SSA.Pool.LeR` and are also exported
under Krishnaswami's spelling `SSA.SC.Pool.LeR`.

| Rule | Run-valid prefix | Comparison to supply |
| --- | --- | --- |
| `bind_right_runs` | `c` returns a `Z` | Compare `d z` and `d' z` for each admitted `(z, r)`. |
| `bind_elim_runs` | `c` returns a `Y ⊕ Z` | Compare the continuations only for `(Sum.inr z, r)`. Both sides return `y` unchanged on `Sum.inl y`. |
| `node_runs` | `Tree.op a` | Compare `κ z` and `κ' z` for each admitted response and part. The conclusion compares `Tree.node a κ` with `Tree.node a κ'`. |

For the first rule take `hc : ValidRuns M sem Mid Sp D c p`.
At **every** finite reservation `K ⊇ D`, if `K` supports `Tree.ret z`
and `(z, r) ∈ Mid K`, supply `LeR M sem Sp K (d z) (d' z) r`.
The part is the returned `r`. The test has no separate support
premise for `r`. Both continuation functions have support in a common
finite `sd ⊆ D`. The ambient hypotheses are W1 (support of a join
is the union), `PersAct` for every base action, machine equivariance,
`NoInvent` and equivariance of formula interpretation.

[`LeR`][order] gives validity of both composites with unrestricted
return post and the specified `Sp`. From left to right it preserves
the finished pool and observer endpoint, reachable observer states,
autonomous divergence at an endpoint, infinitely many marked observer
moves, and joint deadlock with a live thread at an endpoint. These
rules require no threadwise `SafeDRev` premise and give no termination
or fairness guarantee. To carry a comparison at `p` to a larger part,
see [framing without a principal stop](run-cong-frame.md), stage 2, row 3.
[Loop uniformity on valid runs](krishnaswami-unif-runs.md), row 5, uses
`bind_right_runs` to compare successive rounds under a change of loop state.

## How the return is handled

1. [`SyncC` and `SyncV`][reading] carry two pools through a run.
   One contains the unfinished prefix threads. The other contains
   the resumed computation. Validity of the prefix is maintained
   beside `E.resume` with the **source** continuation. Before a return,
   [`rmerge_step` and `rmerge_move`][merge] reassemble a transition
   for either continuation. The reverse direction transfers deadness.
2. Only the principal can return in the first pool. [`SyncV.gone`][sync]
   reads its result at the source reservation and moves it to the
   second pool. No further switch is possible. `SyncV.switch` first
   compares the source with the target pool running `d z` at that id.
   It transports soundness back to this intermediate pool and uses
   single-thread replacement to put `d' z` there.
3. The target may know fewer names. `PoolLe.of_until_sub` and
   `StuckAt.fewer` transport the observations to that smaller
   reservation. The proof never transports `Mid` between reservations.
   [Sequencing validity](run-bind.md) accounts for the two validity
   fields separately.

## A fork/join example

Krishnaswami's [N5][n5] gives a child a cell containing zero. The
child stops, the parent joins it and reads the cell. The join
annotation admits any value. The run postcondition guarantees the
original zero cell. The [Lean client][client] prefixes any comparison
at this cell by N5, using `LeR.mono` for larger reservations. It also
proves that threadwise safety with that postcondition fails.

## Using the rule in both directions

Save this client as `Both.lean` and run
`lake env lean -DautoImplicit=false -DwarningAsError=true Both.lean`.
On the returning branch of the sum no comparison is needed.

```lean
module
import Silmaril.SSA.RunCong.Bind.Thms

namespace SSA.Pool
open Nom
open scoped ProdAlg

example {A F W Y Z : Type} [DecidableEq A] [Infinite A] [NomSepAlg A W]
    [Nominal A F] [Nominal A Y] [Nominal A Z] {S : ActSig}
    [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
    {M : Machine A S W} {sem : F → Set (Part A W F)}
    (hw : NomSepAlg.W1 A W) (hm : ∀ a, M.PersAct a) (he : M.Equivariant)
    (hi : M.NoInvent) (hs : ∀ (π : FinPerm A) φ r, r ∈ sem φ → π • r ∈ sem (π • φ))
    {D : Finset A} {p : Part A W F} {Mid : Finset A → Set ((Y ⊕ Z) × Part A W F)}
    {Sp : Finset A → Set (Part A W F)} {c : Tree (thrSigF A F S).R (Y ⊕ Z)}
    {d e : Z → Tree (thrSigF A F S).R Y}
    (hd : FunSupports (↑D : Set A) d) (hf : FunSupports (↑D : Set A) e)
    (hc : ValidRuns M sem Mid Sp D c p)
    (both : ∀ K z r, D ⊆ K → Supports (↑K : Set A) (Tree.ret z : Tree (thrSigF A F S).R Z) →
      (Sum.inr z, r) ∈ Mid K → EquivR M sem Sp K (d z) (e z) r) :
    EquivR M sem Sp D (Tree.bind c (Sum.elim Tree.ret d)) (Tree.bind c (Sum.elim Tree.ret e)) p :=
  ⟨LeR.bind_elim_runs hw hm he hi hs hd hf subset_rfl hc (fun K z r a b m => (both K z r a b m).1),
   LeR.bind_elim_runs hw hm he hi hs hf hd subset_rfl hc (fun K z r a b m => (both K z r a b m).2)⟩

end SSA.Pool
```

## Reproduce the checks

The [versioned root][root] extends [the preceding release](../krishnaswami-relabel-sound.md).
The two intermediate commits `212a869c` and `0af874d6` have the same
Lean tree as `b386361f`. See the [file hashes](../delta-bind-runs.tsv)
and [29 source declarations](../bind-runs-names.tsv).
The client checks the exports and their owning headers, including
the constructors, recursors and record fields.

```sh
make check CHECK_TARGETS='+Silmaril.SSA.KrishnaswamiBindRuns.Thms +Silmaril.SSA.RunCong.Bind.Thms'
lake env lean -DautoImplicit=false -DwarningAsError=true tests/ssa/krishnaswami/BindRuns.lean
lake env leanchecker --fresh Silmaril.SSA.KrishnaswamiBindRuns.Thms
lake env lean --run tests/ssa/krishnaswami/ClosureAudit.lean 3 KrishnaswamiBindRuns
node tests/ssa/krishnaswami/check_docs.cjs
```

The audit starts at all constants of the new version, including
implementation modules, and follows transitive dependencies.
For the complete version history, run the preceding release’s audit
with `815 KrishnaswamiBindRuns` in place of `812`, keeping its list
of earlier imports.

[notice]: ../../../../NOTICES/KrishnaswamiSSA/README.md#sequencing-on-valid-runs
[small]: ../../../../Silmaril/SSA/RunCong/Bind/Thms.lean
[root]: ../../../../Silmaril/SSA/KrishnaswamiBindRuns/Thms.lean
[rules]: ../../../../Silmaril/SSA/KrishnaswamiBindRuns/Thread/PoolLeRCongRuns/Thms.lean
[proof]: ../../../../Silmaril/Proofs/SSA/KrishnaswamiBindRuns/Thread/PoolLeRCongRuns.lean
[order]: ../../../../Silmaril/SSA/KrishnaswamiRunSafety/Thread/PoolLeR/Defs.lean
[merge]: ../../../../Silmaril/SSA/KrishnaswamiBindRuns/Thread/PoolResumeMerge/Thms.lean
[reading]: ../../../../Silmaril/SSA/KrishnaswamiBindRuns/Thread/PoolSyncRuns/Defs.lean
[sync]: ../../../../Silmaril/SSA/KrishnaswamiBindRuns/Thread/PoolSyncRuns/Thms.lean
[n5]: ../../../../Silmaril/SSA/KrishnaswamiRuns/Std/ValidNotSafe/Thms.lean
[client]: ../../../../tests/ssa/krishnaswami/BindRuns.lean
