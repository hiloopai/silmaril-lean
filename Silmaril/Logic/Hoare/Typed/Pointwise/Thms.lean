module

public import Silmaril.Logic.Hoare.Typed.Pointwise.Defs

public section

namespace Silmaril.Logic.Hoare.Typed.Pointwise

variable {P : Program} (M : Pointwise P) {i : P.Input} {o : P.Output}
  (c : P.Code i o) (q : M.Post i o)

theorem wlp_eq : wlp M.logic c q = {s | M.valid c q s} := rfl

theorem wp_eq : wp M.logic c q = {s | M.valid c q s ∧ M.ends c s} := rfl

/-- Closure under arbitrary unions of preconditions, even the empty one. -/
theorem partial_iUnion {J : Type*} (p : J → Set (M.State i)) :
    PartialCorrectness M.logic (⋃ j, p j) c q ↔ ∀ j, PartialCorrectness M.logic (p j) c q := by
  simp only [partial_iff_le_wlp]
  exact Set.iUnion_subset_iff

theorem total_iUnion {J : Type*} (p : J → Set (M.State i)) :
    TotalCorrectness M.logic (⋃ j, p j) c q ↔ ∀ j, TotalCorrectness M.logic (p j) c q := by
  simp only [total_iff_le_wp]
  exact Set.iUnion_subset_iff

end Silmaril.Logic.Hoare.Typed.Pointwise
