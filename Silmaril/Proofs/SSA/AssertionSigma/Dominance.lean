module

public import Silmaril.SSA.AssertionSigma.Dominance.Defs

/-! Openness of composite partial maps in a presheaf category. -/

public section

namespace Silmaril.SSA.AssertionSigma.Dominance.Proofs

open CategoryTheory Opposite

universe u

variable {C : Type u} [SmallCategory C] {D : Dominance C} {A B E : PSh C}

theorem open_comp (p : D.Map A B) (q : D.Map B E) {i : C} (x : A.obj (op i)) :
    D.Open ((p.toPartialGraph.comp q.toPartialGraph).domain x) := by
  let s := (p.toPartialGraph.comp q.toPartialGraph).domain x
  have incl : s ≤ p.toPartialGraph.domain x := fun _ _ ⟨_, y, h, _⟩ => ⟨y, h⟩
  change D.Open s
  rw [← inf_eq_right.mpr incl]
  apply D.local_inf _ _ (p.domain_open x)
  rintro j f ⟨y, hy⟩
  have e : s.pullback f = q.toPartialGraph.domain y := by
    apply Sieve.ext
    intro k g
    change (∃ z, ∃ w ∈ p.val k (A.map (g ≫ f).op x), z ∈ q.val k w) ↔
      (q.val k (B.map g.op y)).Nonempty
    have a : B.map g.op y ∈ p.val k (A.map (g ≫ f).op x) := by simpa using p.restrict g hy
    exact ⟨fun ⟨z, _, b, c⟩ => ⟨z, p.single b a ▸ c⟩, fun ⟨z, c⟩ => ⟨z, _, a, c⟩⟩
  rw [e]
  exact q.domain_open y

end Silmaril.SSA.AssertionSigma.Dominance.Proofs
