module

public import Silmaril.Prelude.PackedNat.Words.Defs
public import Silmaril.Prelude.PackedNat.Thms
import Init.Omega

/-! Proofs for `Silmaril.Prelude.PackedNat.Words.Thms`. -/

@[expose] public section

namespace Silmaril.Proofs.Prelude.PackedNat.Words

open Silmaril Silmaril.PackedNat

theorem toBool_ofBool (b : Bool) : toBool (ofBool b) = b := by cases b <;> rfl

theorem ofBool_toBool (x : PackedNat 1) : ofBool (toBool x) = x := by
  rcases x with ⟨v, h⟩
  apply PackedNat.ext
  show (Nat.testBit v 0).toNat = v
  match v, h with
  | 0, _ => rfl
  | 1, _ => rfl

theorem toU64s_ofU64s (lo hi : UInt64) : (Packed128.ofU64s lo hi).toU64s = (lo, hi) := by
  simp only [Packed128.toU64s, Packed128.ofU64s, low_join, high_join]; rfl

theorem ofU64s_toU64s (x : Packed128) : Packed128.ofU64s x.toU64s.1 x.toU64s.2 = x := by
  simp only [Packed128.toU64s, Packed128.ofU64s]
  exact join_low_high 64 64 x

theorem splitU64_joinU32 (lo hi : UInt32) : splitU64 (joinU32 lo hi) = (lo, hi) := by
  simp only [splitU64, joinU32]
  rw [show ofUInt64 (toUInt64 (join (ofUInt32 lo) (ofUInt32 hi))) = join (ofUInt32 lo) (ofUInt32 hi)
    from rfl, low_join, high_join]; rfl

theorem joinU32_splitU64 (u : UInt64) : joinU32 (splitU64 u).1 (splitU64 u).2 = u := by
  simp only [splitU64, joinU32]
  rw [show ofUInt32 (toUInt32 (low 32 32 (ofUInt64 u))) = low 32 32 (ofUInt64 u) from rfl,
    show ofUInt32 (toUInt32 (high 32 32 (ofUInt64 u))) = high 32 32 (ofUInt64 u) from rfl,
    join_low_high]; rfl

theorem splitU32_joinU16 (lo hi : UInt16) : splitU32 (joinU16 lo hi) = (lo, hi) := by
  simp only [splitU32, joinU16]
  rw [show ofUInt32 (toUInt32 (join (ofUInt16 lo) (ofUInt16 hi))) = join (ofUInt16 lo) (ofUInt16 hi)
    from rfl, low_join, high_join]; rfl

theorem joinU16_splitU32 (u : UInt32) : joinU16 (splitU32 u).1 (splitU32 u).2 = u := by
  simp only [splitU32, joinU16]
  rw [show ofUInt16 (toUInt16 (low 16 16 (ofUInt32 u))) = low 16 16 (ofUInt32 u) from rfl,
    show ofUInt16 (toUInt16 (high 16 16 (ofUInt32 u))) = high 16 16 (ofUInt32 u) from rfl,
    join_low_high]; rfl

theorem splitU16_joinU8 (lo hi : UInt8) : splitU16 (joinU8 lo hi) = (lo, hi) := by
  simp only [splitU16, joinU8]
  rw [show ofUInt16 (toUInt16 (join (ofUInt8 lo) (ofUInt8 hi))) = join (ofUInt8 lo) (ofUInt8 hi)
    from rfl, low_join, high_join]; rfl

theorem joinU8_splitU16 (u : UInt16) : joinU8 (splitU16 u).1 (splitU16 u).2 = u := by
  simp only [splitU16, joinU8]
  rw [show ofUInt8 (toUInt8 (low 8 8 (ofUInt16 u))) = low 8 8 (ofUInt16 u) from rfl,
    show ofUInt8 (toUInt8 (high 8 8 (ofUInt16 u))) = high 8 8 (ofUInt16 u) from rfl,
    join_low_high]; rfl

theorem splitU8_joinU4 (lo hi : PackedNat 4) : splitU8 (joinU4 lo hi) = (lo, hi) := by
  simp only [splitU8, joinU4]
  rw [show ofUInt8 (toUInt8 (join lo hi)) = join lo hi from rfl, split_join]

theorem joinU4_splitU8 (u : UInt8) : joinU4 (splitU8 u).1 (splitU8 u).2 = u := by
  simp only [splitU8, joinU4]
  rw [join_split]; rfl

theorem splitU2_joinU1 (lo hi : Bool) : splitU2 (joinU1 lo hi) = (lo, hi) := by
  simp only [splitU2, joinU1, low_join, high_join, toBool_ofBool]

theorem joinU1_splitU2 (x : PackedNat 2) : joinU1 (splitU2 x).1 (splitU2 x).2 = x := by
  simp only [splitU2, joinU1, ofBool_toBool]
  exact join_low_high 1 1 x

end Silmaril.Proofs.Prelude.PackedNat.Words
