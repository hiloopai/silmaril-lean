module

public import Silmaril.Proofs.SSA.BasePreservation.AllocationCongruence.Inline.Regions

/-! # Lift under a label binder and test the original interpretation

New results for Neel Krishnaswami's *ssa-v2*, base §§4.7–4.8 and S2.
See `NOTICES/KrishnaswamiSSA` and
`docs/ssa/ssa-v2/comparisons/allocation-congruence.md`. -/

public section
noncomputable section

namespace SSA.BasePreservation.AllocationCongruence.Inline
open Nom Ref SSA.Std SepAlg BaseStructure Standard Escape JointExits ObservedBlock.Example
open scoped ProdAlg

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig}
local notation "Md" => model N
local notation "E" => HeapTypicality.effects N
local notation "Done" => LTyR.arr (I := model N) Ty.unit Assn.top Fx.one

namespace Proofs
variable (k : ℕ) (σ : Subst Params Δ)
open InlineModel

private def under (σ : Subst Params Δ) : Subst Params (Addr :: Δ) :=
  (Subst.ofRen (Ren.wk (A := Addr))).comp σ.lift

private theorem term_under (r : RTm Md Params (.arr .unit) .reg) :
    r.subst (under σ) = r.wk.subst σ.lift := by
  rw [under, ← subst_subst, ← wk_eq_subst]

private theorem input_under :
    (input N).substS (under σ) = (input N).wk.substS σ.lift := by
  rw [under, ← Assn.substS_substS, Assn.substS_ofRen]
  rfl

theorem labels (φ : Fx) :
    WithAlloc (subst (heapSubst N) (labelEquation N k φ) σ) := by
  have d := equation (N := N) k (under σ)
  change WithAlloc (.eqReg Done ((inlined N k).c.subst (under σ))
    ((RTm.specTm (input N) (output N k)).subst (under σ)) ((input N).substS (under σ))) at d
  erw [term_under, term_under, input_under] at d
  simp only [labelEquation, subst, RTm.subst, csubst] at d ⊢
  exact .congLam d

theorem label :
    WithAlloc (subst (heapSubst N) (labelTyping N k .tot .detNb) σ) := by
  have d := region (N := N) k (under σ)
  change WithAlloc (.reg .tot Done ((program N k).subst (under σ)) ((input N).substS (under σ)) .detNb) at d
  rw [term_under, input_under] at d
  simp only [labelTyping, subst, RTm.subst, csubst] at d ⊢
  exact .lam (𝓔 := E) (ε := Fx.detNb) d

theorem shifted_body :
    Proven (.reg .part Done ((observed N k).ren (Ren.wk (A := Addr)).lift)
      (post (numT k) (input N).wk) Fx.none) := by
  have d := (specialized_tail (N := N) k (Subst.ofRen (Ren.wk (A := Addr)))).1
  rw [Subst.lift_ofRen, subst_ofRen, Assn.substS_ofRen] at d
  exact .subEffectReg (.forgetReg d) (Fx.le_none _)

theorem failure : WithAlloc (instanceEq N k) ∧ ¬ Interpreted (instanceEq N k) := by
  have h := expand_eq (Γ := Addr :: Params) (L := Done) (shifted_body (N := N) k)
  have d := (AllocationCongruence.sound h).2.1
  exact ⟨h, rejects k (fun _ _ x => x.1) d (fun _ => rfl)⟩

end Proofs
end SSA.BasePreservation.AllocationCongruence.Inline
