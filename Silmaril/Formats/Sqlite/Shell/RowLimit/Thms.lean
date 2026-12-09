module

public import Silmaril.Formats.Sqlite.Shell.RowLimit.Defs

public section
namespace Silmaril.Formats.Sqlite.Shell.RowLimit

variable {α : Type}

theorem apply_negative (rows : List α) (count offset : Int) (h : count < 0) :
    (ofInt count offset).apply rows = rows.drop offset.toNat := by
  simp only [apply, ofInt, h, ↓reduceIte, Option.getD_none]
  exact List.take_of_length_le (by simp)

/-- Each retained position refers to the same row in the original order,
shifted by the nonnegative offset. Positions past either bound are absent. -/
theorem getElem?_apply (rows : List α) (count offset : Int) (i : Nat) :
    ((ofInt count offset).apply rows)[i]? =
      if count < 0 ∨ i < count.toNat then rows[offset.toNat + i]? else none := by
  by_cases h : count < 0
  · rw [apply_negative rows count offset h, List.getElem?_drop, ite_eq_left (Or.inl h)]
  · simp [ofInt, h, List.getElem?_take, List.getElem?_drop]

end Silmaril.Formats.Sqlite.Shell.RowLimit
