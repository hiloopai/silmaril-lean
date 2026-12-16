module

public import Silmaril.SSA.Krishnaswami9BA.Thread.TEqChoice.Thms
public import Silmaril.SSA.Krishnaswami9BA.Conc.LePool.Thms
public import Silmaril.SSA.Krishnaswami9BA.Conc.EqTEqLaw.Thms
public import Silmaril.SSA.Krishnaswami9BA.Conc.Thread.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolBridgeNode.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/LeTEq.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

/-!
# Refinement in equality at a type is refinement of the first segment
(notes/concurrent/equations.md 4.11, "Refinement", (b))

`r ≤ r'` is notation for the equation `r ⊕ r' = r'` (`CJudg.le`, `Conc/Le.lean`).  Here the
equation is read in equality at a type (`TEqAt`, `EqSem.ofTEq`).  It is not the order of pools,
and it is not a simulation order: it is one half of `≈_T`, in which the first segment of `r` is
below that of `r'` and the ends are related by `≈_T`, so that after the first thread node the
two regions are equal at the type.

* `SegLeAt L r r' P`: at each part of `P`, the first segment of `r` is below that of `r'` along
  frames, with ends related by `≈_T` (`Machine.RelHalf` at `EndRel`): one half of the clause
  `seg` of `≈_T`.  It is `≤¹` of the notes.
* `teqAt_le_iff`: **`r ⊕ r' ≈_T r'` if and only if `r` and `r'` are valid and `SegLeAt`**.
  Both ways.  `ceqReg_ofTEq_le_iff`: the same of an equation of the instance `EqSem.ofTEq`.
* `teqAt_iff_le`: `r ≈_T r'` if and only if `r ≤ r'` and `r' ≤ r`.
* `teqAt_le_choice_left`, `teqAt_le_choice_right`: `r ≤ r ⊕ r'` and `r' ≤ r ⊕ r'`, for valid
  regions.
* `TEqAt.of_le_newlock`: **under `newlock` it is equality**: `newlock[R]; a ≤ newlock[R]; a'`
  gives `a ≈_T a'` at each part that the clause of `newlock` gives.
* `not_teqAt_le_newlock`: so `newlock[R]; a ≤ newlock[R]; (a ⊕ b)` is false in equality at a
  type, for `a` and `b` two exits with two values, at a precondition with a part where the
  formula `R` has the empty part; and `poolLeAt_newlock_choice`: it holds as pools, for valid
  regions.  The continuations are in `≤`: `a ≤ a ⊕ b` (`teqAt_le_choice_left`).
-/

@[expose] public section

noncomputable section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I} {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy}
  {L : LTyRD16 T.parts Γ l} {r r' : CTm9BA T Γ ξ l .reg} {P : CAssnD16 T Γ}

/-- **The first segment of `r` is below that of `r'`, with ends related by `≈_T`**, at each
part of `P`, knowing the names of the environment and of the part, or more.  It is one half of
the clause `seg` of `≈_T` (`Machine.TEqF`). -/
def SegLeAt (L : LTyRD16 T.parts Γ l) (r r' : CTm9BA T Γ ξ l .reg) (P : CAssnD16 T Γ) : Prop :=
  ∀ γ : I.env Γ, ∀ q ∈ P.sat γ, ∀ D : Finset 𝔸, supp γ ⊆ D → supp q.1 ⊆ D →
    I.Mt.RelHalf (fun G e e' h' => EndRel T.sem (I.Mt.TEqRev T.sem)
      (Machine.namesPost (postDD16 L γ q.2)) (fun _ => ∅) G e e' (h', q.1.2)) D
      (Tree.cut (r.den γ)) (Tree.cut (r'.den γ)) q.1.1

/-- Two regions that are equal at the type: the first segment of the first is below that of
the second. -/
theorem TEqAt9BA.segLeAt (h : TEqAt9BA L r r' P) : SegLeAt L r r' P :=
  fun γ q hq D hD hqD => (h γ q hq D hD hqD).unfold.seg.left

end Ref

end SSA
