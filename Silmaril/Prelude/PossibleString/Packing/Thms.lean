module

public import Silmaril.Prelude.PossibleString.Packing.Defs

@[expose] public section

namespace Silmaril.PossibleString

variable {bytes : Nat}

@[simp] theorem decodeLE_encodeLE_of_length {xs : List UInt8}
    (h : xs.length = bytes) (x : PackedNat (8 * bytes))
    (hx : encodeLE? bytes xs = some x) : decodeLE x = xs := by
  exact PackedNat.toListLE_of_ofListLE?_of_length hx (by simpa using h)

@[simp] theorem decodeBE_encodeBE_of_length {xs : List UInt8}
    (h : xs.length = bytes) (x : PackedNat (8 * bytes))
    (hx : encodeBE? bytes xs = some x) : decodeBE x = xs := by
  unfold decodeBE encodeBE? at *
  rw [PackedNat.toListLE_of_ofListLE?_of_length hx (by simpa using h)]
  simp

@[simp] theorem encodeLE_decodeLE (x : PackedNat (8 * bytes)) :
    encodeLE? bytes (decodeLE x) = some x := by
  exact PackedNat.ofListLE?_toListLE (by simp) x

@[simp] theorem encodeBE_decodeBE (x : PackedNat (8 * bytes)) :
    encodeBE? bytes (decodeBE x) = some x := by
  unfold encodeBE? decodeBE
  rw [List.reverse_reverse]
  exact PackedNat.ofListLE?_toListLE (by simp) x

/-- A zero byte is retained as an observed value, while an empty set is a hole. -/
theorem hole_distinct_from_zero :
    (∅ : Set UInt8) ≠ {0} := by
  intro h
  have : (0 : UInt8) ∈ (∅ : Set UInt8) := by rw [h]; simp
  exact this.elim

/-- The byte pattern `A3 9C 20 E7` has distinct little- and big-endian words. -/
theorem a3_9c_20_e7_endian :
    (encodeLE? 4 [0xA3, 0x9C, 0x20, 0xE7]).map decodeLE =
      some [0xA3, 0x9C, 0x20, 0xE7] ∧
    (encodeBE? 4 [0xA3, 0x9C, 0x20, 0xE7]).map decodeBE =
      some [0xA3, 0x9C, 0x20, 0xE7] ∧
    (encodeLE? 4 [0xA3, 0x9C, 0x20, 0xE7] ≠ encodeBE? 4 [0xA3, 0x9C, 0x20, 0xE7]) := by
  decide +kernel

/-- Empty and zero-byte inputs retain their exact width boundaries. -/
theorem packing_empty_and_zero :
    encodeLE? 0 [] = some 0 ∧ encodeLE? 1 [0] = some 0 := by
  constructor <;> decide +kernel

end Silmaril.PossibleString
