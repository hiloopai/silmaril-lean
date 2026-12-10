module

public import Silmaril.Calculi.ForspTypedCategory.Observation.Defs

/-! # Satisfaction of typed ground equations and refinements -/

namespace Silmaril.Calculi.ForspTypedCategory.Proofs

open CategoryTheory ForspTyped Forsp.Reference

variable {A B : Interface} (f g : A ⟶ B) (hg : B.stack.Ground)

private theorem behavior (hg : B.stack.Ground) (x : A.Space) (y : B.stack.Meaning) :
    (x, y) ∈ (stackModel A B).behavior (eraseProgram f) ↔
      (∃ st, Related A.ctx A.stack x st) ∧ (semantics.map f x).2 = y := by
  change (stackView A B).observe ((stackModel A B).meaning (eraseProgram f)) x y ↔ _
  have he := ForspCategory.Model.meaning_concrete rules (Forsp.graph handler) (stackView A B) (eraseProgram f)
  rw [show (stackModel A B).meaning _ = _ from he]
  exact stackView_iff f hg x y

public theorem refinement_iff (hg : B.stack.Ground) :
    (stackModel A B).Sat (.le (eraseProgram f) (eraseProgram g)) ↔ SameStack f g := by
  constructor
  · intro h z
    have hf := (behavior f hg _ _).mpr ⟨⟨z.store, z.related⟩, rfl⟩
    exact ((behavior g hg _ _).mp (h hf)).2.symm
  · rintro h ⟨x, y⟩ hf
    obtain ⟨⟨st, hx⟩, eq⟩ := (behavior f hg x y).mp hf
    exact (behavior g hg x y).mpr ⟨⟨st, hx⟩, (h ⟨x, st, hx⟩).symm.trans eq⟩

public theorem equation_iff (hg : B.stack.Ground) :
    (stackModel A B).Sat (.eq (eraseProgram f) (eraseProgram g)) ↔ SameStack f g := by
  constructor
  · intro h
    exact (refinement_iff f g hg).mp (le_of_eq h)
  · intro h
    exact Set.Subset.antisymm ((refinement_iff f g hg).mpr h)
      ((refinement_iff g f hg).mpr (fun z => (h z).symm))

public theorem full_refinement
    (h : (stackModel A B).full.Sat (.le (eraseProgram f) (eraseProgram g))) (z : Realization A) :
    Indistinguishable f g z.store := by
  intro C k hk y
  let M := stackModel A C
  have seq := M.full_le_seq h (show M.full.Sat (.le (eraseProgram k) (eraseProgram k)) from
    fun _ hr => hr)
  have obs := M.of_full _ seq
  have comp (u : A ⟶ B) : eraseProgram (u ≫ k) = (eraseProgram u).seq (eraseProgram k) :=
    erasure.map_comp u k
  rw [← comp f, ← comp g] at obs
  have eq := (refinement_iff (f ≫ k) (g ≫ k) hk).mp obs z
  rw [← ground_iff (f ≫ k) (.refl _) z.related hk, ← ground_iff (g ≫ k) (.refl _) z.related hk, eq]

end Silmaril.Calculi.ForspTypedCategory.Proofs
