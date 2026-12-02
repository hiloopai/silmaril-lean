module

public import Silmaril.Prelude.PackedNat.Log.Defs
public import Silmaril.Prelude.PackedNat.Thms
import Silmaril.Proofs.Prelude.PackedNat.Log

/-! # The log-byte-size family: theorems

Values of `join`, `low` and `high`, both round trips, the byte order of a join (left half =
low bytes), uniform pages and exclusive or. Proofs are in `Silmaril.Proofs.Prelude.PackedNat.Log`.
-/

@[expose] public section

namespace Silmaril.PackedLog

variable {h : Nat}

theorem val_join (a b : PackedLog h) : (join a b).val = a.val + 2 ^ (8 * 2 ^ h) * b.val :=
  Proofs.Prelude.PackedNat.Log.val_join a b

theorem val_low (x : PackedLog (h + 1)) : (low x).val = x.val % 2 ^ (8 * 2 ^ h) :=
  Proofs.Prelude.PackedNat.Log.val_low x

theorem val_high (x : PackedLog (h + 1)) : (high x).val = x.val / 2 ^ (8 * 2 ^ h) :=
  Proofs.Prelude.PackedNat.Log.val_high x

@[simp] theorem low_join (a b : PackedLog h) : low (join a b) = a :=
  Proofs.Prelude.PackedNat.Log.low_join a b

@[simp] theorem high_join (a b : PackedLog h) : high (join a b) = b :=
  Proofs.Prelude.PackedNat.Log.high_join a b

@[simp] theorem join_low_high (x : PackedLog (h + 1)) : join (low x) (high x) = x :=
  Proofs.Prelude.PackedNat.Log.join_low_high x

@[simp] theorem split_join (a b : PackedLog h) : split (join a b) = (a, b) := by
  rw [split, low_join, high_join]

@[simp] theorem join_split (x : PackedLog (h + 1)) : join (split x).1 (split x).2 = x :=
  join_low_high x

/-- The left half holds bytes `0 … 2 ^ h - 1`, the right half the bytes above. -/
theorem getByte_join (a b : PackedLog h) (i : Nat) :
    (join a b).getByte i = if i < 2 ^ h then a.getByte i else b.getByte (i - 2 ^ h) :=
  Proofs.Prelude.PackedNat.Log.getByte_join a b i

theorem getByte_low (x : PackedLog (h + 1)) {i : Nat} (hi : i < 2 ^ h) :
    (low x).getByte i = x.getByte i := by
  conv => rhs; rw [← join_low_high x, getByte_join, ite_eq_left hi]

theorem getByte_high (x : PackedLog (h + 1)) (i : Nat) :
    (high x).getByte i = x.getByte (2 ^ h + i) := by
  conv => rhs; rw [← join_low_high x, getByte_join, ite_eq_right (by omega), Nat.add_sub_cancel_left]

theorem getByte_uniform (b : UInt8) {i : Nat} (hi : i < 2 ^ h) : (uniform h b).getByte i = b :=
  Proofs.Prelude.PackedNat.Log.getByte_uniform b h hi

@[simp] theorem uniform_zero (h : Nat) : uniform h 0 = 0 :=
  Proofs.Prelude.PackedNat.Log.uniform_zero h

@[simp] theorem join_zero_zero : join (0 : PackedLog h) 0 = 0 := by
  rw [← uniform_zero h, ← uniform, uniform_zero]

@[simp] theorem low_zero : low (0 : PackedLog (h + 1)) = 0 := by
  rw [← join_zero_zero, low_join]

@[simp] theorem high_zero : high (0 : PackedLog (h + 1)) = 0 := by
  rw [← join_zero_zero, high_join]

theorem join_xor (a c b d : PackedLog h) : join a b ^^^ join c d = join (a ^^^ c) (b ^^^ d) :=
  Proofs.Prelude.PackedNat.Log.join_xor a c b d

end Silmaril.PackedLog
