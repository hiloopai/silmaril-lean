module

public import Silmaril.Logic.Lem.Library.Numbers.Thms
import Silmaril.Proofs.Logic.Lem.Library.Numbers.Division

/-! # When does signed conversion commute with word division in Num? -/

public section
namespace Silmaril.Logic.Lem.Library.Numbers.Division

/-- The sign bit on a one-bit word would make the quotient of equal
nonzero operands negative. Both widths in Num satisfy the size bound. -/
theorem quotient_iff {w} (p : Profile) (x y : BitVec w) (size : 2 ≤ w) (nz : y.toInt ≠ 0) :
    (x.udiv y).toInt = p.quotient x.toInt y.toInt ↔
      (0 ≤ x.toInt ∧ 0 < y.toInt) ∨ y.toInt = 1 ∨ x.toInt = 0 ∨ x = y :=
  Proofs.quotient p x y size nz

/-- Remainder agreement can hold even when the quotients differ. -/
theorem remainder_iff {w} (p : Profile) (x y : BitVec w) (nz : y.toInt ≠ 0) :
    (x.umod y).toInt = p.remainder x.toInt y.toInt ↔
      (0 < y.toInt ∧ (0 ≤ x.toInt ∨ y.toNat ∣ 2^w)) ∨ x.toInt = 0 ∨ x = y :=
  Proofs.remainder p x y nz

/-- At zero the word operations agree with Isabelle. In HOL4 the
integer results are parameters, shared with the aliases in Num_extra. -/
theorem zero {w} (x : BitVec w) :
    (x.udiv 0).toInt = 0 ∧ (x.umod 0).toInt = x.toInt := by
  change (x / 0).toInt = 0 ∧ (x % 0).toInt = x.toInt
  simp

end Silmaril.Logic.Lem.Library.Numbers.Division
