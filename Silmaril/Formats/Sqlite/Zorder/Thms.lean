module

public import Silmaril.Formats.Sqlite.Zorder.Defs
import Silmaril.Proofs.Formats.Sqlite.Zorder.Interleave

public section
namespace Silmaril.Formats.Sqlite.Zorder

/-- An axis digit fits exactly when its position is inside the budget. -/
theorem position_lt_iff {bits n : Nat} (axis : Fin n) (k : Nat) :
    position axis k < bits ↔ k < axisWidth bits axis :=
  Proofs.Formats.Sqlite.Zorder.position_lt_iff axis k

/-- Extraction reads the code bit at the axis digit's position. -/
theorem extract_digit {bits n : Nat} (z : BitVec bits) (axis : Fin n) {k : Nat}
    (inside : k < axisWidth bits axis) :
    (extract z axis).getLsbD k = z.getLsbD (position axis k) :=
  Proofs.Formats.Sqlite.Zorder.extract_digit z axis inside

/-- Interleaving writes each admitted digit to the corresponding code bit. -/
theorem interleave_digit {bits n : Nat} (positive : 0 < n) (x : Coordinates bits n)
    (axis : Fin n) {k : Nat} (inside : k < axisWidth bits axis) :
    (interleave positive x).getLsbD (position axis k) = (x axis).getLsbD k :=
  Proofs.Formats.Sqlite.Zorder.interleave_digit positive x axis inside

/-- Every axis recovers its original bounded coordinate. -/
theorem extract_interleave {bits n : Nat} (positive : 0 < n) (x : Coordinates bits n)
    (axis : Fin n) : extract (interleave positive x) axis = x axis :=
  Proofs.Formats.Sqlite.Zorder.extract_interleave positive x axis

/-- Extracting all axes and re-interleaving recovers every bounded code. -/
theorem interleave_extract {bits n : Nat} (positive : 0 < n) (z : BitVec bits) :
    interleave positive (extract z) = z :=
  Proofs.Formats.Sqlite.Zorder.interleave_extract positive z

/-- Equal codes identify the same bounded coordinate tuple. -/
theorem interleave_injective {bits n : Nat} (positive : 0 < n) :
    Function.Injective (interleave (bits := bits) positive) := by
  intro x y h
  funext axis
  simpa only [extract_interleave] using congrArg (fun z => extract z axis) h

end Silmaril.Formats.Sqlite.Zorder
