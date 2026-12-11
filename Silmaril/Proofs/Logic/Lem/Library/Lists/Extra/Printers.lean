module

public import Silmaril.Logic.Lem.Library.Lists.Extra.Thms

public section
namespace Silmaril.Logic.Lem.Library.Lists.Extra.Printers.Proofs
variable {α : Type}

/-- The singleton and long clauses specify LAST away from nil. -/
theorem last_clauses (g : List α → α) :
    ((∀ x, g [x] = x) ∧ (∀ x y xs, g (x :: y :: xs) = g (y :: xs))) ↔
      g = Extra.last (g []) := by
  constructor
  · rintro ⟨one, more⟩
    funext xs
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      cases xs with
      | nil => exact one x
      | cons y ys => rw [more, ih, Extra.last]
  · intro eq
    exact ⟨fun x => congrFun eq [x], fun x y xs =>
      (congrFun eq (x :: y :: xs)).trans (congrFun eq (y :: xs)).symm⟩

theorem front_clauses (g : List α → List α) :
    (g [] = [] ∧ (∀ x, g [x] = []) ∧ (∀ x y xs, g (x :: y :: xs) = x :: g (y :: xs))) ↔
      g = List.dropLast := by
  constructor
  · rintro ⟨nil, one, more⟩
    funext xs
    induction xs with
    | nil => exact nil
    | cons x xs ih =>
      cases xs with
      | nil => exact one x
      | cons y ys => rw [more, ih, List.dropLast_cons_cons]
  · rintro rfl
    exact ⟨rfl, fun _ => rfl, fun _ _ _ => List.dropLast_cons_cons⟩

end Silmaril.Logic.Lem.Library.Lists.Extra.Printers.Proofs
