module

public import Silmaril.SSA.ImplementationDerivations.Generators.Defs
import Silmaril.Proofs.SSA.ImplementationDerivations.Generators

/-! Finite sets and regular languages are closed under the generator
substitutions of (H3). Respecting generator comparisons is a separate test. -/

public section

namespace SSA.Ref.ImplementationDerivations.Generators

variable {α β : Type}

section Finite

variable [DecidableEq β] (h : α → Finset β) {R : α → α → Prop} {Q : β → β → Prop}

theorem actions_empty : actions h ∅ = ∅ := by simp [actions]

theorem actions_union [DecidableEq α] (s t : Finset α) :
    actions h (s ∪ t) = actions h s ∪ actions h t := by
  ext b
  simp only [actions, Finset.mem_biUnion, Finset.mem_union, or_and_right, exists_or]

/-- For the finite-set order it suffices to check the comparison
on generators, including the argument equalities and wildcard cases. -/
theorem actions_covered (compat : ∀ a b, R a b → Covered Q (h a) (h b))
    {s t : Finset α} (le : Covered R s t) : Covered Q (actions h s) (actions h t) :=
  Proofs.actions_covered h compat le

theorem actions_all (s : Finset α) (p : β → Prop) :
    (∀ b ∈ actions h s, p b) ↔ ∀ a ∈ s, ∀ b ∈ h a, p b := by
  simp only [actions, Finset.mem_biUnion]
  aesop

end Finite

/-- Regular substitution preserves the order of the source word,
even when the images can accept the empty word. -/
theorem regex_matches (f : α → RegularExpression β) (t : RegularExpression α) :
    (regex f t).matches' = language (fun a => (f a).matches') t.matches' :=
  Proofs.regex_matches f t

theorem regex_le (f : α → RegularExpression β) {t u : RegularExpression α}
    (h : t.matches' ≤ u.matches') : (regex f t).matches' ≤ (regex f u).matches' := by
  rw [regex_matches, regex_matches]
  rintro w ⟨x, hx, hw⟩
  exact ⟨x, h hx, hw⟩

end SSA.Ref.ImplementationDerivations.Generators
