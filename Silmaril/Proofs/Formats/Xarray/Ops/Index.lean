module

public import Silmaril.Formats.Xarray.Ops.Defs

public section

namespace Silmaril.Proofs.Formats.Xarray.Ops

open Silmaril.Formats.Xarray

theorem ofPositions?_toPositions (shape : Shape) (index : shape.Index) :
    Shape.Index.ofPositions? shape (Shape.Index.toPositions shape index) = some index := by
  induction shape with
  | nil => cases index; rfl
  | cons extent shape ih =>
    obtain ⟨i, tail⟩ := index
    simp [Shape.Index.ofPositions?, Shape.Index.toPositions, i.isLt, ih tail]

theorem toPositions_of_ofPositions? (shape : Shape) (positions : List Nat) (index : shape.Index)
    (h : Shape.Index.ofPositions? shape positions = some index) :
    Shape.Index.toPositions shape index = positions := by
  induction shape generalizing positions with
  | nil =>
    cases index
    cases positions <;> simp_all [Shape.Index.ofPositions?, Shape.Index.toPositions]
  | cons extent shape ih =>
    cases positions with
    | nil => simp [Shape.Index.ofPositions?] at h
    | cons i positions =>
      by_cases bound : i < extent
      · cases found : Shape.Index.ofPositions? shape positions with
        | none => simp [Shape.Index.ofPositions?, bound, found] at h
        | some tail =>
          have eq : (⟨i, bound⟩, tail) = index := by
            apply Option.some.inj
            simpa [Shape.Index.ofPositions?, Shape.Index, bound, found] using h
          subst index
          simp [Shape.Index.toPositions, ih positions tail found]
      · simp [Shape.Index.ofPositions?, bound] at h

end Silmaril.Proofs.Formats.Xarray.Ops
