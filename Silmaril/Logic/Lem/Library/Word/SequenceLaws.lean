module

public import Silmaril.Logic.Lem.Library.Word.Sequence
import Silmaril.Proofs.Logic.Lem.Library.Word.Sequence

/-! # Canonical prefixes and exact two's complement conversion -/

public section
namespace Silmaril.Logic.Lem.Library.Word.BitSeq

theorem length_boolList (x : BitSeq) (n : Nat) : (boolList n x).length = n := by
  simp [boolList]; omega

theorem fromBoolList_none (bs : List Bool) : fromBoolList bs = none ↔ bs = [] := by
  simp [fromBoolList]

theorem clean_twice (x : BitSeq) : x.clean.clean = x.clean := Proofs.clean_twice x
theorem clean_test (x : BitSeq) (i : Nat) : x.clean.testBit i = x.testBit i := Proofs.clean_test x i
theorem clean_value (x : BitSeq) : x.clean.toInteger = x.toInteger := Proofs.clean_value x

/-- Signed interpretation of the explicit prefix, with the sign added at its high end. -/
theorem integer_eq (s : Bool) (bs : List Bool) : integer s bs = (signedBits s bs).toInt :=
  Proofs.integer_eq s bs

theorem integer_bit (s : Bool) (bs : List Bool) {n i : Nat} (lt : i < n) :
    (BitVec.ofInt n (integer s bs)).getLsbD i = bs.getD i s :=
  Proofs.integer_bit s bs lt

theorem integer_trim (s : Bool) (bs : List Bool) : integer s (trim s bs) = integer s bs :=
  Proofs.integer_trim s bs

theorem infinite_length (i : Int) : (infinite i).len = none := by cases i <;> rfl

/-- The two inverse laws for the source boolListFromInteger and integerFromBoolList. -/
theorem integer_infinite (i : Int) : integer (infinite i).sign (infinite i).low = i := by
  simpa only [toInteger, clean, prefixBits, infinite_length, integer_trim] using Proofs.infinite_value i

theorem infinite_integer (s : Bool) (bs : List Bool) :
    infinite (integer s bs) = ⟨none, s, trim s bs⟩ :=
  Proofs.infinite_integer s bs

theorem resize_zero (x : BitSeq) : resize (some 0) x = x.clean := Proofs.resize_zero x

theorem resize_value (x : BitSeq) {n} (pos : 0 < n) :
    (resize (some n) x).len = some n ∧
      (resize (some n) x).toInteger = (BitVec.ofInt n x.toInteger).toInt :=
  Proofs.resize_value x pos

theorem fromInteger_unbounded (i : Int) : (fromInteger none i).toInteger = i := by
  have h : fromInteger none i = (infinite i).clean := by cases i <;> rfl
  rw [h, clean_value, Proofs.infinite_value]

theorem fromInteger_zero (i : Int) : fromInteger (some 0) i = fromInteger none i := by
  unfold fromInteger; rw [resize_zero]; cases i <;> rfl

/-- Even an out-of-range integer has the same signed value as the machine
conversion when the requested sequence length is positive. -/
theorem fromInteger_finite (i : Int) {n} (pos : 0 < n) :
    (fromInteger (some n) i).len = some n ∧
      (fromInteger (some n) i).toInteger = (BitVec.ofInt n i).toInt := by
  simpa only [fromInteger, Proofs.infinite_value] using resize_value (infinite i) pos

/-- A machine word survives conversion to a finite sequence and back. -/
theorem machine_roundtrip {n} (pos : 0 < n) (x : BitVec n) :
    BitVec.ofInt n (fromInteger (some n) x.toInt).toInteger = x := by
  rw [(fromInteger_finite _ pos).2, BitVec.ofInt_toInt, BitVec.ofInt_toInt]

theorem test_finite (x : BitSeq) {n i} (h : x.len = some n) (lt : i < n) :
    x.testBit i = some ((BitVec.ofInt n x.toInteger).getLsbD i) :=
  Proofs.test_finite x h lt

theorem test_outside (x : BitSeq) {n i} (h : x.len = some n) (ge : n ≤ i) :
    x.testBit i = none := by simp [testBit, h, ge]

theorem test_fromInteger (x : Int) {n i} (lt : i < n) :
    (fromInteger (some n) x).testBit i = some ((BitVec.ofInt n x).getLsbD i) := by
  obtain ⟨len, eq⟩ := fromInteger_finite x (show 0 < n by omega)
  rw [test_finite _ len lt, eq, BitVec.ofInt_toInt]

end Silmaril.Logic.Lem.Library.Word.BitSeq
