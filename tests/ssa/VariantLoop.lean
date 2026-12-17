module

import Silmaril.SSA.VariantLoop.Thms

/-! A positive rule and two obstructions for Neel Krishnaswami's O1. -/

noncomputable section
namespace SSA.Pool.VariantLoop.Client
open Designated Designated.Ref Designated.SC Designated.SC.Std Nom
open TotalBounds.Example (T Γ K holding before)
open scoped Pointwise ProdAlg

variable (γ : (model ℕ).env Γ)

-- Apply the semantic rule to an actual label. Witness functions and
-- their supports are constructed internally.
example : TotalBounds.Lab Example.finish Example.loop Example.entry.ex :=
  fix_std Example.wf Example.exit_total Example.body_total (fun γ => ⟨_, Example.cover γ⟩)

-- A fresh name is admitted as a ghost, although it cannot be used as
-- a public index. The smaller and larger bounding trees differ.
open Example in
example (z : ℕ) (hz : z ∉ supp γ) :
    ¬ supp (𝔸 := ℕ) (Val.name z) ⊆ supp γ ∧
      holding γ.2 higher ∈ entry.at (γ, .name z) beginPhase ∧
      holding γ.2 higher ∈ entry.at (γ, .num 2) beginPhase ∧
      holding γ.2 before ∈ entry.at (γ, .num 2) beginPhase ∧
      upper γ.2 1 beginPhase ≠ upper γ.2 2 beginPhase := by
  rw [Val.supp_name, at_entry, at_entry]
  obtain ⟨h₁, h₂, _, h₃, h₄⟩ := overlap γ.2
  exact ⟨fun inc => hz (inc (Finset.mem_singleton_self _)), h₁, h₂, h₃, h₄⟩

-- One explicit witness at both ceilings, at the same reservation.
open Example in
example (D : Finset ℕ) (hd : supp γ ∪ supp beginPhase ⊆ D) (hp : supp (holding γ.2 before).1 ⊆ D) :
    let b := releaseN γ.2 (acquireN γ.2 (Tree.ret ()))
    TotalBounds.Bounds (finish.at γ) D (loop.den γ beginPhase) b (holding γ.2 higher) ∧
      TotalBounds.Bounds (finish.at γ) D (loop.den γ beginPhase) b (holding γ.2 before) ∧
      ¬ TotalBounds.Bounds (goal γ.2) D (Tree.dagger Example.step beginPhase) (Tree.dagger Example.step beginPhase)
        (holding γ.2 before) := by
  obtain ⟨_, h₁, _, h₂, _⟩ := overlap γ.2
  exact ⟨common γ ⟨.num 2, h₁⟩ D hd hp, common γ ⟨.num 2, h₂⟩ D hd hp, not_self γ.2 D⟩

-- Uniform round premises still yield a pointwise conclusion when
-- different initial holdings need different slices.
open TotalBounds.Example in
example (x : (model ℕ).lab K) :
    TotalBounds.Pointwise ((result .none).at γ) (supp γ ∪ supp x) (loop.den γ x) ((entry .none).ex.at γ x) ∧
      ¬ TotalBounds.Lab (result .none) loop (entry .none).ex := by
  refine ⟨fix_pointwise Heap.w1 SSA.Std.equivariantD16 SSA.Std.noInventD16 SSA.Std.localActD16
    (rigid_std_lab _) (rigid_std_lab _) wf (handler_total _) (body_total _)
    (Example.one_round_feedback γ .none) x ?_, not_loop (m := 1) (.inl rfl) (by simp [before])⟩
  rw [LTyR.at_ex]
  exact fun q ⟨n, h⟩ => ⟨n, Set.mem_univ _, h⟩

-- Now fix even the initial ghost. The obstruction is at feedback.
open Example in
example :
    TotalBounds.Lab Example.Split.out (CTm.stoup (ξ := Comp.all Γ)) Example.Split.out ∧
      TotalBounds.Lab Example.Split.bodyPost Example.body.wkG Example.Split.entry ∧
      Example.Split.entry.ex.at γ beginPhase = Example.Split.entry.at (γ, .num 2) beginPhase ∧
      ¬ TotalBounds.Lab Example.Split.out loop Example.Split.entry.ex := by
  refine ⟨Example.Split.exit_total, Example.Split.body_total, Example.Split.entry_two γ, fun h => ?_⟩
  have u := h γ beginPhase
  rw [Example.Split.entry_two γ] at u
  exact Example.Split.no_bound γ u

-- Both sets of round effects hold. The existing effect rule needs
-- only partial run validity of the body, which follows from its bounds.
open Example in
example : V4b3f8f5b.SC.CEffLabR finish loop entry.ex := by
  refine fix_effect Heap.w1 SSA.Std.equivariantD16 SSA.Std.noInventD16 SSA.Std.localActD16
    body_total (V4b3f8f5b.SC.CEffLabR.stoup _) ?_
  rintro π δ (u | u) hp q _ D _ _ <;> cases u
  · exact V4b3f8f5b.SC.EffAtR.ret (L := Example.bodyPost) (e := .inr endPhase)
      (supports_iff_supp.mp (fun _ _ => rfl)) hp
  · exact V4b3f8f5b.SC.EffAtR.ret (L := Example.bodyPost) (e := .inl ())
      (supports_iff_supp.mp (fun _ _ => rfl)) hp

open Example in
example : V4b3f8f5b.SC.CEffLabR Example.Split.out loop Example.Split.entry.ex := by
  refine fix_effect Heap.w1 SSA.Std.equivariantD16 SSA.Std.noInventD16 SSA.Std.localActD16
    Example.Split.body_total (V4b3f8f5b.SC.CEffLabR.stoup _) ?_
  rintro π δ (u | u) hp q _ D _ _ <;> cases u
  · exact V4b3f8f5b.SC.EffAtR.ret (L := Example.Split.bodyPost) (e := .inr endPhase)
      (supports_iff_supp.mp (fun _ _ => rfl)) hp
  · exact V4b3f8f5b.SC.EffAtR.ret (L := Example.Split.bodyPost) (e := .inl ())
      (supports_iff_supp.mp (fun _ _ => rfl)) hp

#print axioms SSA.Pool.VariantLoop.fix_std
#print axioms SSA.Pool.VariantLoop.Example.common
#print axioms SSA.Pool.VariantLoop.Example.Split.no_bound

end SSA.Pool.VariantLoop.Client
