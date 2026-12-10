module

public import Silmaril.Numeric.Ieee754.NaNBox48.Defs
import Silmaril.Numeric.Ieee754.Thms

public section

namespace Silmaril.Proofs.Numeric.Ieee754.NaNBox48

open Silmaril.Numeric.Ieee754 Silmaril.Numeric.Ieee754.NaNBox48

theorem encode_of_decode {x : Binary64} {w : BitVec 48} (h : decode x = some w) :
    encode w = x := by
  unfold Silmaril.Numeric.Ieee754.NaNBox48.decode at h
  split at h
  · rename_i ht
    have he : x.bits.extractLsb' 48 16 = tag := eq_of_beq ht
    rw [← Option.some.inj h, encode, ← he]
    exact congrArg Binary.mk (BitVec.extractLsb'_append_extractLsb' (w := 16) (len := 48))
  · contradiction

theorem fields_encode (w : BitVec 48) :
    (encode w).fields = ⟨false, 2047, 2 ^ 51 + 2 ^ 48 + w.toNat⟩ := by
  let b : Std.Fields := ⟨false, 2047, 2 ^ 51 + 2 ^ 48 + w.toNat⟩
  have hf : b.frac < 2 ^ 52 := by
    have := w.isLt
    dsimp [b]
    omega
  have hp : (tag ++ w).toNat = b.toNat Std.Interchange.binary64.encoding := by
    rw [BitVec.toNat_append_eq_mul_add]
    change 0x7ff9 * 2 ^ 48 + w.toNat = 0 + 2047 * 2 ^ 52 + (2 ^ 51 + 2 ^ 48 + w.toNat)
    omega
  have h := Binary.fields_pack (F := Std.Interchange.binary64) b (by change 2047 < 2 ^ 11; decide) hf
  rw [← hp, BitVec.ofNat_toNat] at h
  exact h

private theorem quietBit (w : BitVec 48) :
    (2 ^ 51 + 2 ^ 48 + w.toNat).testBit 51 = true := by
  rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]
  have := w.isLt
  omega

theorem isQuiet_encode (w : BitVec 48) :
    Std.Interchange.binary64.isQuiet (encode w).fields = true := by
  rw [fields_encode]
  change ((2047 == 2047 && (2 ^ 51 + 2 ^ 48 + w.toNat != 0)) &&
    (2 ^ 51 + 2 ^ 48 + w.toNat).testBit 51) = true
  rw [quietBit]
  simp

theorem datum_encode (w : BitVec 48) : (encode w).datum = .nan false := by
  rw [Binary.datum, fields_encode]
  change (if 2 ^ 51 + 2 ^ 48 + w.toNat = 0 then Std.Datum.inf false
    else .nan (!(2 ^ 51 + 2 ^ 48 + w.toNat).testBit 51)) = _
  rw [quietBit]
  simp

end Silmaril.Proofs.Numeric.Ieee754.NaNBox48
