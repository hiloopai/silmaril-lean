module

public import Silmaril.Logic.Hoare.Transport.Resources

/-! # Recover the join conditions by testing singleton assertions -/

public section

namespace Silmaril.Logic.Hoare.Transport.Proofs

open Separation

variable {S T : Resource} {p : T.carrier → S.carrier}

theorem sep_iff : PreservesSep S T p ↔ MapsJoin S T p ∧ LiftsSplit S T p := by
  constructor
  · intro h
    constructor
    · intro a b c j
      have k : c ∈ T.sep (p ⁻¹' {p a}) (p ⁻¹' {p b}) := ⟨a, b, j, rfl, rfl⟩
      rw [← h] at k
      obtain ⟨_, _, r, rfl, rfl⟩ := k
      exact r
    · intro x y c j
      have k : c ∈ p ⁻¹' S.sep {x} {y} := ⟨x, y, j, rfl, rfl⟩
      rw [h] at k
      exact k
  · rintro ⟨m, l⟩ P F
    ext c
    constructor
    · rintro ⟨x, y, j, u, v⟩
      obtain ⟨a, b, r, rfl, rfl⟩ := l j
      exact ⟨a, b, r, u, v⟩
    · rintro ⟨a, b, j, u, v⟩
      exact ⟨p a, p b, m j, u, v⟩

theorem wand_iff : PreservesWand S T p ↔ MapsJoin S T p ∧ LiftsExtension S T p := by
  constructor
  · intro h
    constructor
    · intro a b c j
      have k : a ∈ p ⁻¹' S.wand {p b} {z | S.join (p a) (p b) z} := by
        rintro _ _ r rfl
        exact r
      rw [h] at k
      exact k b c j rfl
    · intro a y z j
      let Q := {v | ∃ b c, T.join a b c ∧ p b = y ∧ p c = v}
      have k : a ∈ T.wand (p ⁻¹' {y}) (p ⁻¹' Q) :=
        fun b c r hy => ⟨b, c, r, hy, rfl⟩
      rw [← h] at k
      exact k y z j rfl
  · rintro ⟨m, l⟩ P Q
    ext a
    constructor
    · exact fun h b c j u => h (p b) (p c) (m j) u
    · intro h y z j u
      obtain ⟨b, c, r, rfl, rfl⟩ := l j
      exact h b c r u

theorem assertion_preimage {A B : Signature} (M : Model A) (N : Model B)
    (f : A.Atom → B.Atom) (p : N.resource.carrier → M.resource.carrier)
    (hatom : ∀ a, p ⁻¹' M.atom a = N.atom (f a))
    (hemp : p ⁻¹' {M.resource.unit} = {N.resource.unit})
    (hsep : PreservesSep M.resource N.resource p)
    (hwand : PreservesWand M.resource N.resource p) (a : Assertion A) :
    p ⁻¹' a.denote M = (a.map f).denote N := by
  induction a with
  | atom a => exact hatom a
  | emp => exact hemp
  | neg _ i => exact congrArg (·ᶜ) i
  | conj _ _ i j => exact congrArg₂ (· ∩ ·) i j
  | sep _ _ i j => exact (hsep _ _).trans (congrArg₂ _ i j)
  | wand _ _ i j => exact (hwand _ _).trans (congrArg₂ _ i j)

end Silmaril.Logic.Hoare.Transport.Proofs
