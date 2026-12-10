module

public import Silmaril.Numeric.Ieee754.Defs

/-! Error-free addition algorithms with separately rounded packed operations. -/

@[expose] public section

namespace Silmaril.Numeric.EFT.Add

open Ieee754

variable {F : Std.Interchange}

/-- The exact signed value of a finite word. Both zero encodings denote zero. -/
def value? (x : Binary F) : Option ℚ :=
  match x.datum with
  | .fin s m => some (Std.signed s m)
  | _ => none

/-- High and low words in the same format. Construction imposes no invariant. -/
structure Sum (F : Std.Interchange) where
  hi : Binary F
  lo : Binary F
  deriving DecidableEq, Repr

/-- Three nearest-even operations. Supply the larger magnitude first. -/
def fastTwoSum (a b : Binary F) : Sum F :=
  let s := a + b
  let v := s - a
  ⟨s, b - v⟩

/-- Knuth's six nearest-even operations, in one format without contraction. -/
def twoSum (a b : Binary F) : Sum F :=
  let s := a + b
  let v := s - a
  let u := s - v
  let db := b - v
  let da := a - u
  ⟨s, da + db⟩

/-- The signed value of a nearest-even grid rounding, before overflow.
The distance equality rules out a sign reversal for nonzero values. -/
structure Rounded (f : Std.BinFormat) (x r : ℚ) : Prop where
  mag : f.grid.RoundMag .nearestTiesToEven (decide (x < 0)) |x| |r|
  dist : |x - r| = abs (|x| - |r|)

/-- Finite components with a nearest-even head and an exact tail. -/
def Sum.Exact (z : Sum F) (q : ℚ) : Prop :=
  ∃ h, value? z.hi = some h ∧ Rounded F.fmt q h ∧ value? z.lo = some (q - h)

end Silmaril.Numeric.EFT.Add
