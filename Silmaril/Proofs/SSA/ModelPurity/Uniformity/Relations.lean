module

public import Silmaril.SSA.Krishnaswami.Model.Rel.Thms

/-!
Uniformity with relational changes of state for Neel Krishnaswami's
finite-reachability interpretation. Transfer a run in each direction.
-/

public section

namespace Silmaril.SSA.ModelPurity.Proofs

open _root_.SSA.TypeModel.Rel

universe u
variable {Δ A A' B : Type u}

theorem rel_uniformity (h : Δ × A → Set A') (g : Δ × A → Set (B ⊕ A))
    (g' : Δ × A' → Set (B ⊕ A'))
    (sq : bind g (case (pure fun p => Sum.inl p.2) (fun p => Sum.inr '' h (p.1.1, p.2))) =
      bind h (fun p => g' (p.1.1, p.2))) :
    iter g = bind h (fun p => iter g' (p.1.1, p.2)) := by
  funext ⟨d, a⟩
  ext b
  have exit (x : A) (b : B) :
      Sum.inl b ∈ g (d, x) ↔ ∃ y ∈ h (d, x), Sum.inl b ∈ g' (d, y) := by
    have e := Set.ext_iff.mp (congrFun sq (d, x)) (Sum.inl b)
    constructor
    · exact fun hx => e.mp ⟨.inl b, hx, rfl⟩
    · intro hy
      obtain ⟨z | z, hz, he⟩ := e.mpr hy
      · exact Sum.inl.inj he ▸ hz
      · obtain ⟨_, _, bad⟩ := he
        cases bad
  have next (x : A) (y' : A') :
      (∃ x', Sum.inr x' ∈ g (d, x) ∧ y' ∈ h (d, x')) ↔
        ∃ y ∈ h (d, x), Sum.inr y' ∈ g' (d, y) := by
    have e := Set.ext_iff.mp (congrFun sq (d, x)) (Sum.inr y')
    constructor
    · rintro ⟨x', hx, hy⟩
      exact e.mp ⟨.inr x', hx, y', hy, rfl⟩
    · intro hy
      obtain ⟨z | z, hz, he⟩ := e.mpr hy
      · cases he
      · obtain ⟨_, hy', eq⟩ := he
        exact ⟨z, hz, Sum.inr.inj eq ▸ hy'⟩
  change Run g d a b ↔ ∃ y ∈ h (d, a), Run g' d y b
  constructor
  · intro path
    induction path with
    | done hx =>
      obtain ⟨y, hy, last⟩ := (exit ..).mp hx
      exact ⟨y, hy, .done last⟩
    | step hx _ ih =>
      obtain ⟨y', hy', path⟩ := ih
      obtain ⟨y, hy, edge⟩ := (next ..).mp ⟨_, hx, hy'⟩
      exact ⟨y, hy, .step edge path⟩
  · rintro ⟨y, hy, path⟩
    induction path generalizing a with
    | done last => exact .done ((exit ..).mpr ⟨_, hy, last⟩)
    | step edge _ ih =>
      obtain ⟨x', hx, hy'⟩ := (next ..).mpr ⟨_, hy, edge⟩
      exact .step hx (ih _ hy')

end Silmaril.SSA.ModelPurity.Proofs
