module

public import Silmaril.Calculi.ForspTypedCategory.Erasure.Defs

/-! # Naturality and ground observations of the erasure functor -/

public section
namespace Silmaril.Calculi.ForspTypedCategory.Proofs

open CategoryTheory ForspTyped Forsp.Reference

variable {A B : Interface}

theorem concrete_iff (f : A ⟶ B) (z : Realization A) (r : Partial.Outcome String Int64 Prim World) :
    (Except.ok z.store, r) ∈ (concrete.map f).rel ↔ r = .ok (lift f z).store := by
  change Partial.denote rules (Forsp.graph handler) (eraseProgram f).body z.store r ↔ _
  rw [eraseProgram_body]
  exact transport_iff f (.refl _) z r

theorem natural (f : A ⟶ B) :
    (realizations ⋙ RelCat.graphFunctor).map f ≫ storeGraph B = storeGraph A ≫ concrete.map f := by
  apply RelCat.Hom.ext
  apply Set.ext
  rintro ⟨z, r⟩
  change (∃ y, lift f z = y ∧ r = .ok y.store) ↔
    (∃ s, s = .ok z.store ∧ (s, r) ∈ (concrete.map f).rel)
  constructor
  · rintro ⟨_, rfl, hr⟩
    exact ⟨_, rfl, (concrete_iff f z r).mpr hr⟩
  · rintro ⟨_, rfl, hr⟩
    exact ⟨_, rfl, (concrete_iff f z r).mp hr⟩

theorem stackView_iff (f : A ⟶ B) (hg : B.stack.Ground) (x : A.Space) (y : B.stack.Meaning) :
    (stackView A B).observe (ForspCategory.denote rules (Forsp.graph handler) (eraseProgram f)) x y ↔
      (∃ st, Related A.ctx A.stack x st) ∧ (semantics.map f x).2 = y := by
  constructor
  · rintro ⟨st, _, hx, hr, out, rfl, hy⟩
    let z : Realization A := ⟨x, st, hx⟩
    have he := Except.ok.inj ((concrete_iff f z _).mp hr)
    rw [he] at hy
    exact ⟨⟨st, hx⟩, ground_unique hg (lift f z).related.2 hy⟩
  · rintro ⟨⟨st, hx⟩, rfl⟩
    let z : Realization A := ⟨x, st, hx⟩
    exact ⟨st, _, hx, (concrete_iff f z _).mpr rfl, _, rfl, (lift f z).related.2⟩

end Silmaril.Calculi.ForspTypedCategory.Proofs
