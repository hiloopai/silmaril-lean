module

public import Silmaril.Numeric.Ieee754.NaNBox48.Defs
import Silmaril.Proofs.Numeric.Ieee754.NaNBox48

/-! # Recovery and quiet-NaN classification of tagged binary64 words -/

public section

namespace Silmaril.Numeric.Ieee754.NaNBox48

@[simp] theorem high_encode (w : BitVec 48) : (encode w).bits.extractLsb' 48 16 = tag :=
  BitVec.extractLsb'_append_eq_left

@[simp] theorem low_encode (w : BitVec 48) : (encode w).bits.extractLsb' 0 48 = w :=
  BitVec.extractLsb'_append_eq_right

@[simp] theorem recognizes_encode (w : BitVec 48) : recognizes (encode w) = true := by
  simp [recognizes]

@[simp] theorem decode_encode (w : BitVec 48) : decode (encode w) = some w := by
  simp [decode]

theorem encode_injective : Function.Injective encode := by
  intro a b h
  simpa using congrArg decode h

/-- Successful reads describe exactly the image of the encoder, bit for bit. -/
theorem decode_eq_some_iff (x : Binary64) (w : BitVec 48) :
    decode x = some w ↔ encode w = x :=
  ⟨Proofs.Numeric.Ieee754.NaNBox48.encode_of_decode, fun h => h ▸ decode_encode w⟩

theorem decode_eq_none_iff (x : Binary64) :
    decode x = none ↔ x.bits.extractLsb' 48 16 ≠ tag := by
  simp [decode, recognizes]

theorem fields_encode (w : BitVec 48) :
    (encode w).fields = ⟨false, 2047, 2 ^ 51 + 2 ^ 48 + w.toNat⟩ :=
  Proofs.Numeric.Ieee754.NaNBox48.fields_encode w

@[simp] theorem isQuiet_encode (w : BitVec 48) :
    Std.Interchange.binary64.isQuiet (encode w).fields = true :=
  Proofs.Numeric.Ieee754.NaNBox48.isQuiet_encode w

@[simp] theorem datum_encode (w : BitVec 48) : (encode w).datum = .nan false :=
  Proofs.Numeric.Ieee754.NaNBox48.datum_encode w

/-- All finite, infinite and signaling encodings are rejected. -/
theorem decode_of_not_quiet (x : Binary64) (h : x.datum ≠ .nan false) : decode x = none := by
  cases he : decode x with
  | none => rfl
  | some w => exact (h ((decode_eq_some_iff x w).mp he ▸ datum_encode w)).elim

/-- RISC-V single-in-double register boxing has 32 high ones. -/
theorem decode_high_ones (v : BitVec 32) : decode ⟨BitVec.allOnes 32 ++ v⟩ = none := by
  apply (decode_eq_none_iff _).mpr
  change (BitVec.allOnes 32 ++ v).extractLsb' 48 16 ≠ tag
  rw [BitVec.extractLsb'_append_eq_of_le (by decide : 32 ≤ 48)]
  decide +kernel

/-- Binary arithmetic canonicalizes this NaN even when the other operand is zero. -/
theorem decode_add_zero (w : BitVec 48) : decode (encode w + 0) = none := by
  change decode (Binary.addWith .nearestTiesToEven (encode w) 0).value = none
  rw [Binary.addWith, datum_encode]
  decide +kernel

end Silmaril.Numeric.Ieee754.NaNBox48
