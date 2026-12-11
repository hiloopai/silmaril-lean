module

public import Silmaril.Logic.Lem.Library.Numbers.Thms
import Silmaril.Proofs.Logic.Lem.Library.Numbers.Conversions

/-! # Signed conversion, absolute value and overflow in Num -/

public section
namespace Silmaril.Logic.Lem.Library.Numbers.Conversions

/-- The ordinary word-to-word functions take a signed reading,
convert its magnitude and restore the sign at the new width. -/
theorem cast_value {w} (v : Nat) (x : BitVec w) :
    (if x.toInt < 0 then -BitVec.ofNat v x.toInt.natAbs else BitVec.ofNat v x.toInt.natAbs) =
      x.signExtend v :=
  signedMagnitude v x.toInt

theorem signed_exact_iff {w : Nat} (hw : 0 < w) (i : Int) :
    (BitVec.ofInt w i).toInt = i ↔ -2 ^ (w - 1) ≤ i ∧ i < 2 ^ (w - 1) :=
  ⟨fun h => h ▸ ⟨BitVec.le_toInt _, BitVec.toInt_lt⟩,
   fun h => BitVec.toInt_ofInt_eq_self hw h.1 h.2⟩

theorem narrow_wide {w v : Nat} (hw : w ≤ v) (x : BitVec w) :
    (x.signExtend v).signExtend w = x := by
  change BitVec.ofInt w (x.signExtend v).toInt = x
  rw [BitVec.toInt_signExtend_of_le hw, BitVec.ofInt_toInt]

theorem wide_narrow_iff {w v : Nat} (hp : 0 < w) (hw : w ≤ v) (x : BitVec v) :
    (x.signExtend w).signExtend v = x ↔ -2 ^ (w - 1) ≤ x.toInt ∧ x.toInt < 2 ^ (w - 1) := by
  rw [← BitVec.toInt_inj, BitVec.toInt_signExtend_of_le hw]
  exact signed_exact_iff hp x.toInt

/-- Num tests the signed order before negating modulo the word size. -/
theorem abs_eq {w} (x : BitVec w) :
    (if decide (0 ≤ x.toInt) then x else -x) = x.abs :=
  Proofs.abs_eq x

theorem abs_value {w} (x : BitVec w) : x.abs = BitVec.ofNat w x.toInt.natAbs :=
  Proofs.abs_value x

/-- The magnitude is representable as a signed word except at the minimum. -/
theorem abs_exact_iff {w} (hp : 0 < w) (x : BitVec w) :
    x.abs.toInt = (x.toInt.natAbs : Int) ↔ x ≠ BitVec.intMin w :=
  Proofs.abs_exact_iff hp x

/-- Widening first avoids overflow on the smaller type's minimum. -/
theorem abs_wide_iff {w v} (hp : 0 < w) (hv : w < v) (x : BitVec w) :
    (x.signExtend v).abs = x.abs.signExtend v ↔ x ≠ BitVec.intMin w :=
  Proofs.abs_wide_iff hp hv x

/-- A change of sign on narrowing matters unless the result is
its own negation. -/
theorem abs_narrow_iff {w v} (hw : w ≤ v) (x : BitVec v) :
    let y := x.signExtend w
    y.abs = x.abs.signExtend w ↔ x.msb = y.msb ∨ y = 0 ∨ y = BitVec.intMin w :=
  Proofs.abs_narrow_iff hw x

example : ((BitVec.intMin 32).signExtend 64).abs.toInt = 2147483648 ∧
    ((BitVec.intMin 32).abs.signExtend 64).toInt = -2147483648 := by decide +kernel

example : let x := 2147483649#64
    (x.signExtend 32).abs ≠ x.abs.signExtend 32 := by decide +kernel

end Silmaril.Logic.Lem.Library.Numbers.Conversions
