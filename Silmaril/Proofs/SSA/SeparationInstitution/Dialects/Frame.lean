module

public import Silmaril.SSA.SeparationInstitution.Dialects.Defs

/-!
The private-name argument adapts Neel Krishnaswami's
`Machine.Triple.frame` in `lean/SSA/Run/Frame.lean`. The schedule
stays fixed. At each completed observation, use the finite support
provided by that very exit's `Avoids` witness.
-/

public section
namespace Silmaril.Proofs.SSA.SeparationInstitution.Dialects

open _root_.SSA _root_.SSA.Nom _root_.SSA.SepAlg
open Silmaril.SSA.MemoryDialects Silmaril.SSA.MemoryDialects.Typed
open scoped Pointwise

variable {X : Type} [Nominal Nat X] {σ : State X} {h f hf : Store} {Q : Set (X × Store)}
  {F : Set Store} {sF : Finset Nat}

theorem guarantee_frame {g w fg w' : Store} {aux : Nat → Bool} {s' : World Slot}
    {es : List (Event Slot)} {σ' : State X}
    (out : Guarantee σ w fg Q aux es σ' w' s') (hjfg : Join f g fg) (hfF : f ∈ F)
    (hF : Supports (↑sF : Set Nat) F) : Guarantee σ w g (starPost Q F) aux es σ' w' s' := by
  refine ⟨out.heap, out.replies, out.reaches, out.safe, out.exits, ?_⟩
  intro x hx
  obtain ⟨B, y, u, v, e, fresh, ⟨sQ, sup, disj⟩, split, mem⟩ := out.post x hx
  -- Fix the outcome's free names, the old frame and the postcondition.
  obtain ⟨π, fixed, moved⟩ := exists_fresh_perm B
    ((supp (y, v) \ B) ∪ (supp fg ∪ sQ)) (supp g ∪ (sQ ∪ sF))
    (Finset.disjoint_union_right.mpr ⟨Finset.disjoint_sdiff, Finset.disjoint_union_right.mpr ⟨fresh, disj⟩⟩)
  have hy : π • Res.mk B (y, v) = Res.mk B (y, v) :=
    smul_eq_of_fixes_supp fun a ha => fixed a (by rw [Res.supp_mk] at ha; simp [ha])
  have hfg : π • fg = fg := smul_eq_of_fixes_supp fun a ha => fixed a (by simp [ha])
  have hm : (π • y, π • u) ∈ Q := sup.smul_mem (fun a ha => fixed a (by simp [Finset.mem_coe.mp ha])) mem
  have split' := NomSepAlg.join_smul π split
  rw [hfg] at split'
  obtain ⟨u', left, right⟩ := join_assoc' split' hjfg
  obtain ⟨dg, dpost⟩ := Finset.disjoint_union_right.mp moved
  refine ⟨B.map π.toEmbedding, π • y, u', π • v, e.trans hy.symm, dg, ⟨sQ ∪ sF, ?_, dpost⟩,
    right, π • u, f, hm, hfF, left⟩
  rw [Finset.coe_union]
  exact supports_starPost sup hF

theorem framed_sound (hs : Sound σ h Q) (hj : Join h f hf) (hfF : f ∈ F)
    (hF : Supports (↑sF : Set Nat) F) : Sound σ hf (starPost Q F) := by
  intro g w aux s es σ' w' s' b p hw eq log obs clean
  obtain ⟨fg, hjfg, hjw⟩ := join_assoc hj hw
  exact guarantee_frame (hs hjw eq log obs clean) hjfg hfF hF

end Silmaril.Proofs.SSA.SeparationInstitution.Dialects
