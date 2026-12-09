module

public import Silmaril.Prelude.PackedNat.Log.Defs
public import Silmaril.Prelude.PackedNat.Thms
public import Silmaril.Prelude.PackedNat.Named.Thms
import Silmaril.Proofs.Prelude.PackedNat.Log

/-! # The log-byte-size family: theorems

Values of `join`, `low` and `high`, both round trips, the byte order of a join (left half =
low bytes), uniform pages and exclusive or. Proofs are in `Silmaril.Proofs.Prelude.PackedNat.Log`.
-/

set_option exponentiation.threshold 32768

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

/-! ## Relation to the named widths

`PackedLog h` *is* the named type at heights 4 … 12 (`PackedLog 12 = Packed32768` by `rfl`).
`PackedLog.join`/`low`/`high` agree with the named `ofHalves`/`lowHalf`/`highHalf`:
the low (left) half is the named low half. -/

theorem join_eq_ofHalves_128 (a b : PackedLog 3) : join a b = Packed128.ofHalves a b := rfl

theorem low_eq_lowHalf_128 (x : PackedLog 4) : low x = Packed128.lowHalf x :=
  PackedNat.ext (by rw [val_low, Packed128.val_lowHalf])

theorem high_eq_highHalf_128 (x : PackedLog 4) : high x = Packed128.highHalf x :=
  PackedNat.ext (by rw [val_high, Packed128.val_highHalf])

theorem join_eq_ofHalves_256 (a b : PackedLog 4) : join a b = Packed256.ofHalves a b := rfl

theorem low_eq_lowHalf_256 (x : PackedLog 5) : low x = Packed256.lowHalf x :=
  PackedNat.ext (by rw [val_low, Packed256.val_lowHalf])

theorem high_eq_highHalf_256 (x : PackedLog 5) : high x = Packed256.highHalf x :=
  PackedNat.ext (by rw [val_high, Packed256.val_highHalf])

theorem join_eq_ofHalves_512 (a b : PackedLog 5) : join a b = Packed512.ofHalves a b := rfl

theorem low_eq_lowHalf_512 (x : PackedLog 6) : low x = Packed512.lowHalf x :=
  PackedNat.ext (by rw [val_low, Packed512.val_lowHalf])

theorem high_eq_highHalf_512 (x : PackedLog 6) : high x = Packed512.highHalf x :=
  PackedNat.ext (by rw [val_high, Packed512.val_highHalf])

theorem join_eq_ofHalves_1024 (a b : PackedLog 6) : join a b = Packed1024.ofHalves a b := rfl

theorem low_eq_lowHalf_1024 (x : PackedLog 7) : low x = Packed1024.lowHalf x :=
  PackedNat.ext (by rw [val_low, Packed1024.val_lowHalf])

theorem high_eq_highHalf_1024 (x : PackedLog 7) : high x = Packed1024.highHalf x :=
  PackedNat.ext (by rw [val_high, Packed1024.val_highHalf])

theorem join_eq_ofHalves_2048 (a b : PackedLog 7) : join a b = Packed2048.ofHalves a b := rfl

theorem low_eq_lowHalf_2048 (x : PackedLog 8) : low x = Packed2048.lowHalf x :=
  PackedNat.ext (by rw [val_low, Packed2048.val_lowHalf])

theorem high_eq_highHalf_2048 (x : PackedLog 8) : high x = Packed2048.highHalf x :=
  PackedNat.ext (by rw [val_high, Packed2048.val_highHalf])

theorem join_eq_ofHalves_4096 (a b : PackedLog 8) : join a b = Packed4096.ofHalves a b := rfl

theorem low_eq_lowHalf_4096 (x : PackedLog 9) : low x = Packed4096.lowHalf x :=
  PackedNat.ext (by rw [val_low, Packed4096.val_lowHalf])

theorem high_eq_highHalf_4096 (x : PackedLog 9) : high x = Packed4096.highHalf x :=
  PackedNat.ext (by rw [val_high, Packed4096.val_highHalf])

theorem join_eq_ofHalves_8192 (a b : PackedLog 9) : join a b = Packed8192.ofHalves a b := rfl

theorem low_eq_lowHalf_8192 (x : PackedLog 10) : low x = Packed8192.lowHalf x :=
  PackedNat.ext (by rw [val_low, Packed8192.val_lowHalf])

theorem high_eq_highHalf_8192 (x : PackedLog 10) : high x = Packed8192.highHalf x :=
  PackedNat.ext (by rw [val_high, Packed8192.val_highHalf])

theorem join_eq_ofHalves_16384 (a b : PackedLog 10) : join a b = Packed16384.ofHalves a b := rfl

theorem low_eq_lowHalf_16384 (x : PackedLog 11) : low x = Packed16384.lowHalf x :=
  PackedNat.ext (by rw [val_low, Packed16384.val_lowHalf])

theorem high_eq_highHalf_16384 (x : PackedLog 11) : high x = Packed16384.highHalf x :=
  PackedNat.ext (by rw [val_high, Packed16384.val_highHalf])

theorem join_eq_ofHalves_32768 (a b : PackedLog 11) : join a b = Packed32768.ofHalves a b := rfl

theorem low_eq_lowHalf_32768 (x : PackedLog 12) : low x = Packed32768.lowHalf x :=
  PackedNat.ext (by rw [val_low, Packed32768.val_lowHalf])

theorem high_eq_highHalf_32768 (x : PackedLog 12) : high x = Packed32768.highHalf x :=
  PackedNat.ext (by rw [val_high, Packed32768.val_highHalf])

end Silmaril.PackedLog
