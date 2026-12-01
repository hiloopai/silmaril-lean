module

public import Silmaril.Formats.Linux.Pagemap.KPage.Defs

public section

namespace Silmaril.Proofs.Formats.Linux.Pagemap.KPage

open Silmaril.Formats.Linux.Pagemap

theorem flag_lookup_bit (flag : KPageFlag) : KPageFlag.ofBit? flag.bit.val = some flag := by
  cases flag <;> rfl

theorem flag_lookup_eq_some_iff (index : Nat) (flag : KPageFlag) :
    KPageFlag.ofBit? index = some flag ↔ index = flag.bit.val := by
  constructor
  · intro found
    obtain ⟨bound, _⟩ := List.getElem?_eq_some_iff.mp found
    exact (show KPageFlag.all.Nodup by decide).eq_of_getElem?_eq bound
      (found.trans (flag_lookup_bit flag).symm)
  · rintro rfl
    exact flag_lookup_bit flag

theorem flags_get_decode (word : UInt64) (flag : KPageFlag) :
    (KPageFlags.decode word).get flag = word.toBitVec.getLsbD flag.bit.val := by
  cases flag <;> rfl

private theorem getLsbD_encode_low (flags : KPageFlags) {index : Nat} (bound : index < 27) :
    flags.encode.toBitVec.getLsbD index = ((KPageFlag.ofBit? index).map flags.get).getD false := by
  rw [KPageFlags.encode, UInt64.toBitVec_ofBitVec, BitVec.getLsbD_append, ite_eq_left bound,
    BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE, List.getD_eq_getElem?_getD, List.getElem?_map]
  rfl

theorem flags_get_encode (flags : KPageFlags) (flag : KPageFlag) :
    flags.encode.toBitVec.getLsbD flag.bit.val = flags.get flag := by
  rw [getLsbD_encode_low flags flag.bit.isLt, flag_lookup_bit]
  rfl

private theorem extract_encode_high (flags : KPageFlags) :
    flags.encode.toBitVec.extractLsb' 27 37 = flags.unknownHighBits := by
  rw [KPageFlags.encode, UInt64.toBitVec_ofBitVec, BitVec.extractLsb'_append_eq_left]

theorem flags_decode_encode (flags : KPageFlags) : KPageFlags.decode flags.encode = flags := by
  simp only [KPageFlags.decode, flags_get_encode, extract_encode_high, KPageFlags.get]

theorem flags_encode_decode (word : UInt64) : (KPageFlags.decode word).encode = word := by
  apply UInt64.toBitVec_inj.mp (BitVec.eq_of_getLsbD_eq ?_)
  intro index bound
  by_cases low : index < 27
  · have found : KPageFlag.ofBit? index = some (KPageFlag.all[index]'low) :=
      List.getElem?_eq_some_iff.mpr ⟨low, rfl⟩
    have bit := (flag_lookup_eq_some_iff _ _).mp found
    rw [getLsbD_encode_low _ low, found]
    simp [flags_get_decode, ← bit]
  · rw [KPageFlags.encode, UInt64.toBitVec_ofBitVec, BitVec.getLsbD_append, ite_eq_right low]
    simp [KPageFlags.decode,
      show index - 27 < 37 by omega, show 27 + (index - 27) = index by omega]

end Silmaril.Proofs.Formats.Linux.Pagemap.KPage
