# Which observations follow from the loop simulation square?

**For arbitrary valid threaded bodies, the square and silence
settle three of the five SC tests.** These are completed pools,
finite observer reachability and joint deadlock. Autonomous
divergence at an observer state and infinitely many marked
observer moves are the two tests left by this finite argument.

[The divergence theorem](loop-divergence.md) transfers autonomous
divergence both ways on the standard heap, and divergence after
interaction from original to converted. For any remaining separation,
one fixed observer must allow live original feedback at every depth.

On the standard heap, [terminating private conversions](loop-silent-transfer.md)
also transfer divergence after interaction both ways and infinitely
many marks from converted to original. See the three additional
tests there for the other direction.

[Neel Krishnaswami][notice], *ssa-v2*, `notes/concurrent/ghost.md`,
lines 237–283 and 315–331 at
`40205948d21147ae5b2b42aff969102051e0c930`.
The following are new proofs for his [order on runs][orders].
The [confined][local], [reversible][factor] and
[numeric overwrite][backup] cases settle all five tests. The general case of a silent, total, part-changing
conversion with no thread formers remains open, even with one outcome.

For a store to an owned cell, [the directional rules](loop-flush.md)
also cover both infinite tests. Only the direction from original to
converted needs name retention.

## Direction matters

Use [`SSA.LoopConversion.Labels`][api]. Write `t` and `u` for the
old and new bodies, `h` for the conversion, and `edge h` for its
extension that passes exits unchanged. `a ; b` means `a.ssubst b`.
The two programs are `X = fix e t` and `Y = h ; fix e u`.

| Round premise at the original invariant | Additional test | Result |
| --- | --- | --- |
| `h ; u ≤ t ; edge h` | `h ; ⊥ ≤ ⊥` | `finite_forward` gives `FiniteAt J Y X`. |
| `t ; edge h ≤ h ; u` | None | `finite_backward` gives `FiniteAt J X Y`. |
| [Krishnaswami's typed square][square] in the current SC equality | `h ; ⊥ ≤ ⊥` | `feedback_iff_infinite` characterizes `CEqLab E L X Y J` by `InfiniteAt J X Y ∧ InfiniteAt J Y X`. |

[`Ordered` and `SilentAt`][defs] test `Pool.LeRet` on every
satisfying input and sufficiently large name set. The silence test
uses the final label's result type. `FiniteAt` and `InfiniteAt`
quantify over the same named pool observers. The finite tests
retain the entire final pool on completion and the final observer
state on reachability and joint deadlock.

Supply partial validity of both bodies, the common exit and the
conversion. The SC model assumptions are equivariance, no invention
of names, W1 and locality of the base actions. There is no effect,
termination, empty-token, name-retention or syntactic locality
premise on the labels. The tests allow nondeterministic conversion
and nondeterministic rounds.

If the conversion is [private][private] and totally valid, and
defined instruction response sets are nonempty, `silent_of_private`
proves `SilentAt` for any exit type. It frames back the actual thread
and lock tokens. The original type need not admit an empty token part.

## Why the finite tests transfer

[`unroll_forward` and `unroll_backward`][api] move the comparison
through any finite number of typed rounds. The proof uses both
sequencing rules of the run order. Each unrolling retains the
chosen fallback on exhausted feedback. The comparison at the
fallback needs only the indicated direction.

- To show an old observation in the new loop, use the **entire new
  loop** as the new fallback and prepend the conversion for the old
  fallback. The extracted finite run never needs to use that fallback.
- To show a new observation in the old loop, use **bottom on both
  sides**. Silence supplies the fallback comparison. The
  [replay proof][proof] covers the conversion prefix too, including
  threads it might create. For joint deadlock choose a cut large
  enough to preserve [every live root][heads]. A stuck pool has no
  thread at bottom, so restoring the original loop preserves deadlock.

The cut depth can depend on the particular observation. This
argument does not produce one infinite run by matching arbitrarily
long finite prefixes.

## A conversion that changes the heap

Save as `Prior.lean`. [`save`][save] uses Krishnaswami's child
program to write 1 over 0 and return unit, forgetting the address.
Test only the displayed direction of the square. The bodies may
include fork, join and locks.

```lean
module
import Silmaril.SSA.LoopConversion.Thms

namespace SSA.Designated.SC.Std.PrivateStore
open Designated.Ref SSA.Std LoopConversion.Labels
open scoped ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A]

example (t : Label (A := A) (.prod done loc) loc) (u : Label (A := A) (.prod done done) done)
    (a : CValidLab (.prod output input) t input)
    (b : CValidLab (.prod output output) u output)
    (sq : Ordered input (save.ssubst u) (t.ssubst (edge save))) :
    FiniteAt input (save.ssubst (.fix .stoup u)) (.fix .stoup t) :=
  finite_forward equivariantD16 noInventD16 Heap.w1 localActD16
    (SafeRel.ValidLab.stoup (R := scPart (thr A)) scPart_ret output) a b typed.forget sq
    (silent_of_private equivariantD16 noInventD16 Heap.w1 localActD16
      LoopConversion.Store.bridge.i0 priv typed)

end SSA.Designated.SC.Std.PrivateStore
```

## Can the infinite tests be omitted?

**No for the general SC rule allowing pure conversions too.** The
[history example][history] has a silent, total conversion with
one outcome. The projected rounds agree. Both loops pass the finite
tests. One named observer can make infinitely many marks only beside
the loop that remembers a fresh private name. The other loop would
need an infinite descent in a well-founded rank.

Save as `Marks.lean`. This client of the published counterexample
checks the simulation premises and isolates the failed inclusion.
Its conversion changes no heap. It does not refute the conjecture
restricted to changes of the owned part or to the standard heap.

```lean
module
import Silmaril.SSA.LoopConversion.Thms
import Silmaril.SSA.Refinement.Uniform.Labels.Thms

namespace SSA.Refinement.Uniform.Labels
open Nom Pool SepAlg Designated.SC Designated.Ref LoopConversion
open scoped ProdAlg PoolTraces.Uniformity

noncomputable abbrev runs := PoolOrders.SC.EqSem.pool thr equivariant noInvent w1 localAct

private theorem total : CValidLabT K erase M := by
  intro γ x q hq D _ _ n O _
  exact Machine.safeDTot_retRev (fun π _ => Tree.smul_ret π ()) ⟨hq, fun _ => rfl⟩

private theorem base (γ : model.toInterpretation.env []) (x : ℤ) :
    LoopConversion.Labels.base erase γ x = Tree.ret () := Tree.exits_ret ()

private theorem priv : LoopConversion.Labels.Private erase :=
  ⟨trivial, fun γ x => by rw [base]; exact Machine.Acts.ret _ _⟩

private theorem single : LoopConversion.Labels.Single M erase := by
  intro γ x w _
  rw [base]
  exact Machine.psiDet_iff.mp (Machine.psiDet_ret ∅ _ w) _ _ (join_emp w)

private theorem square : UniformDer.Square runs K M K source target erase := by
  intro γ x q hq D hx hp
  have e := roundEq γ x q hq D hx hp
  exact ⟨e.1, e.2.1, roundRuns γ x q D hq hx hp⟩

open LoopConversion.Labels in
example : CValidLabT K erase M ∧ Single M erase ∧ SilentAt unit M erase ∧
    UniformDer.Square runs K M K source target erase ∧
    FiniteAt M feedbackL feedbackR ∧ FiniteAt M feedbackR feedbackL ∧
    ¬ InfiniteAt M feedbackL feedbackR := by
  have quiet : SilentAt unit M erase :=
    silent_of_private equivariant noInvent w1 localAct progress priv total
  have f := finite_forward equivariant noInvent w1 localAct validExit validSource validTarget validErase
    (fun γ x q hq D hx hp => (square γ x q hq D hx hp).2.2.2) quiet
  have b := finite_backward equivariant noInvent w1 localAct validExit validSource validTarget validErase
    (fun γ x q hq D hx hp => (square γ x q hq D hx hp).2.2.1)
  refine ⟨total, single, quiet, square, b, f, ?_⟩
  intro inf
  have hq : (initial, Obs.none) ∈ M.at () 0 := ⟨0, rfl⟩
  have env : supp (𝔸 := ℤ) () ∪ supp (0 : ℤ) ⊆ {0} :=
    Finset.union_subset (supp_subset fun _ _ => rfl) (by simp [supp_name])
  have a := (b () 0 _ hq {0} env initialEntry.2).1.shows
    (inf () 0 _ hq {0} env initialEntry.2)
  rw [feedbackLDen, feedbackRDen] at a
  exact notShows a

end SSA.Refinement.Uniform.Labels
```

From the repository root run

```sh
m=Silmaril.SSA.LoopConversion.Thms
make check CHECK_TARGETS="+$m"
lake build --wfail +Silmaril.SSA.Refinement.Uniform.Labels.Thms
lake env lean -DautoImplicit=false -DwarningAsError=true Prior.lean
lake env lean -DautoImplicit=false -DwarningAsError=true Marks.lean
lake env leanchecker --fresh "$m"
lake env lean --run tests/ssa/krishnaswami/ClosureAudit.lean 1 LoopConversion
```

[notice]: ../../../../NOTICES/KrishnaswamiSSA/README.md
[orders]: ../krishnaswami-pool-orders.md
[local]: loop-conversion.md
[factor]: loop-factor.md
[api]: ../../../../Silmaril/SSA/LoopConversion/Cuts/Thms.lean
[defs]: ../../../../Silmaril/SSA/LoopConversion/Cuts/Defs.lean
[proof]: ../../../../Silmaril/Proofs/SSA/LoopConversion/Cuts.lean
[private]: ../../../../Silmaril/SSA/LoopConversion/Labels/Defs.lean
[square]: ../../../../Silmaril/SSA/Refinement/UniformDer/Local/Defs.lean
[heads]: ../../../../Silmaril/SSA/Refinement/Context/Cut/Thms.lean
[save]: ../../../../Silmaril/SSA/LoopConversion/Standard/Thms.lean
[history]: outer-uniformity.md
[backup]: loop-backup.md
