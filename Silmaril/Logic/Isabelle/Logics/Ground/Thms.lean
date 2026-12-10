module

public import Silmaril.Logic.Isabelle.Logics.Ground.Defs

@[expose] public section

namespace Silmaril.Logic.Isabelle.Logics.Ground

open CategoryTheory Institution Silmaril.Consequence
open Institution.Metatheory (HolSig)

variable {J K : Type} {S T : HolSig} {D : DerivationSystem J} {E : DerivationSystem K}

theorem clause_mem (a : J → Pure.Sentence S) {r ps j} (h : D.Instance r ps j) (k : S ≤ T) :
    Pure.Sentence.map k (clause a ps j) ∈ (rules D a).obj T :=
  ⟨k, r, ps, j, h, rfl⟩

theorem rules_ne_bot (a : J → Pure.Sentence S) {r ps j} (h : D.Instance r ps j) :
    rules D a ≠ ⊥ :=
  fun e => (show clause a ps j ∈ (⊥ : Axioms).obj S from e ▸ clause_mem a h le_rfl)

theorem clause_map (b : K → Pure.Sentence S) (f : J → K) (ps : List J) (j : J) :
    clause b (ps.map f) (f j) = clause (b ∘ f) ps j := by
  induction ps with
  | nil => rfl
  | cons p _ ih => simp only [List.map_cons, clause, ih, Function.comp_apply]

/-- A native rule translation commuting with the encoding gives raw inclusion. -/
theorem rules_le (h : D.Hom E) {a : J → Pure.Sentence S} {b : K → Pure.Sentence S}
    (e : b ∘ h.f = a) : rules D a ≤ rules E b := by
  rintro U φ ⟨k, r, ps, j, hr, he⟩
  exact ⟨k, h.rule r, ps.map h.f, h.f j, h.map_instance r ps j hr,
    by rwa [clause_map, e]⟩

theorem axioms_le (h : D.Hom E) {a : J ↪ ℕ} {b : K ↪ ℕ} (e : ∀ j, b (h.f j) = a j) :
    axioms D a ≤ axioms E b :=
  rules_le h (funext fun j => Subtype.ext (by simp only [Function.comp_apply, sentence, e j]))

end Silmaril.Logic.Isabelle.Logics.Ground
