# Nonblocking on the same finite observer path

**Neel Krishnaswami** wrote the concurrent calculus and the underlying
effect proofs in *ssa-v2*, revision
`80df7eaef18731316a51ccf036a32b6eb662b033`. See the
[attribution and third-party notice][notice]. The new proofs in
`SSA.NonblockingPaths` complete the path argument left open in
[`Thread/PsiNb`][pin] for concurrent model §5.8 and L3(a).

**The pinned `NbAt` is equivalent to completion along every covered
finite path, with no extra premise.** In one observer, different
paths may reach the same state. The quantifier over *all* named
observers includes one that records the path in its state. The
recording changes neither the frame nor the names known at entry.

| Source claim | Public evidence |
| --- | --- |
| §5.8 finite coverage | [`aruns_iff`, `Runs.names_eq`][api] erase or recover an ordered list of moves in a pinned run. The starting state and each destination, mark and set of fresh names determine the observer path. Repetitions count. |
| The path observer is admissible | [`history_named`, `start_supported`][api] retain the original support bound. The [proof][named] renames the recorded states and fresh names together. Each extension needs only the old support and the names made on that move. |
| An exit or divergence on the same path | [`runs_history_iff`, `ends_history_iff`][api] work after any previous history. [Projection][ends] cancels that prefix and preserves the total observer names. Stationary divergence depends only on the final frame. |
| L3(a) nonblocking in every frame | [`nbAt_iff`, `psiNb_eq`, `ends_of_psiNb`][api] keep the original initial fit, support and knowledge requirements. [`segLaws`][api] transfers the pinned return, frame, bind and loop laws under machine equivariance, no invention, W1 and persistence of every action. |
| §5.8 clause on names | [`framed_exit_names`][api] applies to **every** path exit of a supported nonblocking segment under W1, persistence and no invention. With fixed frame `g`, the final part splits as `h' · g`. The support of `(x, h')` is bounded by initial knowledge, the original owned part and thread-created names. The latter are disjoint from observer-created and initially known names. This uses [the base name clause][base]. |
| Typed segments | [`typed_region`, `typed_label`][typed] give `PiSafe` with the path predicate at every segment in either mode. They use [`CDerOn.valid_std`][std] with equivariance, no invention, W1, W2, local actions, valid specifications and neither effect-transfer rule. [`of_effAt`][typed] accepts the effect certificate independently of how it was derived. |

The completion may use different thread steps, private names and
intermediate parts. It may return after the last move, reach bottom,
or continue forever with the observer stationary. The theorem does
not require a particular thread execution to extend, or every
schedule to progress. Infinite observer paths have a separate
observation in §5.8.

[notice]: ../../../../../NOTICES/KrishnaswamiSSA/README.md
[pin]: ../../../../../Silmaril/SSA/Krishnaswami/Thread/PsiNb/Defs.lean#L28-L32
[api]: ../../../../../Silmaril/SSA/NonblockingPaths/Thms.lean
[typed]: ../../../../../Silmaril/SSA/NonblockingPaths/Typed/Thms.lean
[named]: ../../../../../Silmaril/Proofs/SSA/NonblockingPaths/Named.lean
[ends]: ../../../../../Silmaril/Proofs/SSA/NonblockingPaths/Ends.lean
[base]: ../../../../../Silmaril/SSA/ContextsComparison/Laws/Thms.lean
[std]: ../../../../../Silmaril/SSA/Krishnaswami/Conc/EffStd/Thms.lean

## Public clients

Build with `lake --wfail build +Silmaril.SSA.NonblockingPaths.Typed.Thms +Silmaril.SSA.OuterSoundness.Thms`.
Save each block separately as `Example.lean` and run
`lake env lean -DwarningAsError=true Example.lean`.

The empty path and a marked move creating name 0 reach the same
observer state. The conclusion requires the marked move.

```lean
module
import Silmaril.SSA.NonblockingPaths.Typed.Thms

open SSA SSA.Nom SSA.SepAlg SSA.NonblockingPaths

variable {S : ActSig} {W X : Type} [NomSepAlg ℤ W] [Nominal ℤ X]
  [∀ k, Nominal ℤ (S.Arg k)] [∀ k, Nominal ℤ (S.Ret k)]

private def observer : Env ℤ W where
  Q := Unit
  frame _ := emp
  move _ _ _ _ := True

private instance : MulAction (FinPerm ℤ) (observer (W := W)).Q :=
  inferInstanceAs (MulAction (FinPerm ℤ) Unit)

example (M : Machine ℤ S W) (c : Tree S.R X) (nb : M.NbAt ∅ c emp) :
    Ends M observer ∅ c emp () [⟨{0}, true, ()⟩] {0} () := by
  have named : (observer (W := W)).Named ∅ :=
    ⟨fun π _ _ => (NomSepAlg.smul_emp π).symm, fun _ _ _ _ _ _ _ => trivial,
      fun _ _ _ _ _ _ _ _ _ _ => rfl⟩
  have r : Runs M observer ∅ c emp () [⟨{0}, true, ()⟩] ∅ ({0} ∪ ∅) c emp () :=
    .move trivial (join_emp _) (Finset.disjoint_empty_right _)
      (by rw [supp_emp]; exact Finset.disjoint_empty_right _) (.refl _ _ _ _)
  rw [Finset.union_empty] at r
  exact nbAt_iff.mp nb observer ∅ () () (by rw [supp_emp, Finset.union_empty])
    named (fun _ _ => rfl) ⟨_, join_emp _⟩ _ _ _ _ _ r

#check typed_region
#check typed_label
#print axioms nbAt_iff
#print axioms framed_exit_names
```

On the standard heap, [effect soundness](../../ssa-outer-soundness.md)
also allows effect transfer. The first segment illustrates how to
extract the path predicate from the resulting thread certificate.

```lean
module
import Silmaril.SSA.NonblockingPaths.Typed.Thms
import Silmaril.SSA.OuterSoundness.Thms

open SSA SSA.Ref SSA.Std SSA.Nom SSA.NonblockingPaths
open scoped SSA.ProdAlg

example {Γ : Ctx sig} {l : sig.LTy} {L : LTyR (thr ℤ).parts Γ l}
    {r : CTm (thr ℤ) Γ l .reg} {P : CAssn (thr ℤ) Γ}
    {μ : Mode} {ε : (eff ℤ).E Γ}
    (hd : CDer (specs ℤ) (eff ℤ) (ax ℤ) (.reg μ L r P ε))
    (nb : (eff ℤ).pred .nb ε) (γ : (model ℤ).env Γ)
    (p : LPart ℤ (Heap ℤ) (thr ℤ).Fml) (hp : p ∈ P.sat γ)
    (D : Finset ℤ) (hγ : supp γ ⊆ D) (hk : supp p.1 ⊆ D) :
    nonblocking (model ℤ).Mt _ D (Tree.cut (r.den γ)) p.1.1 := by
  have hc := (OuterSoundness.standard hd).2 .nb ((eff ℤ).has_fx.mpr nb) γ p hp D hγ hk
  exact (of_effAt hc).unfold.seg
```
