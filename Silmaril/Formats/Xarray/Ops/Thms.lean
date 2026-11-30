module

public import Silmaril.Formats.Xarray.Ops.Defs
import Silmaril.Proofs.Formats.Xarray.Ops.Index

public section

namespace Silmaril.Formats.Xarray

universe u v

/-- Checked positional indexing and reading the positions of a logical index are inverse. -/
theorem Shape.Index.ofPositions?_eq_some_iff (shape : Shape) (positions : List Nat)
    (index : shape.Index) :
    ofPositions? shape positions = some index ↔ toPositions shape index = positions := by
  refine ⟨Proofs.Formats.Xarray.Ops.toPositions_of_ofPositions? shape positions index, ?_⟩
  rintro rfl
  exact Proofs.Formats.Xarray.Ops.ofPositions?_toPositions shape index

/-- Positional lookup reads the same cell as direct application to the logical index. -/
theorem Variable.get?_toPositions {α : Type u} {attr : Type v} (value : Variable α attr)
    (index : (shapeOf value.axes).Index) :
    value.get? (Shape.Index.toPositions (shapeOf value.axes) index) = some (value.values index) := by
  simp [Variable.get?, (Shape.Index.ofPositions?_eq_some_iff _ _ _).mpr rfl]

end Silmaril.Formats.Xarray
