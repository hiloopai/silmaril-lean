module

public import Silmaril.Formats.MessagePack.Defs
import all Silmaril.Formats.MessagePack.Defs
import Silmaril.Prelude.Bytes.Digits.Thms
import Init.Data.List.TakeDrop
import Init.Data.SInt.Lemmas
import Init.Omega

namespace Silmaril.Proofs.Formats.MessagePack

open Silmaril.Formats.MessagePack

private theorem length_writeBE (width value : Nat) : (writeBE width value).length = width := by
  simp [writeBE, KBytes.length_unpack]

private theorem readBE_writeBE {width value : Nat} (h : value < 256 ^ width) :
    readBE (writeBE width value) = value := by
  simp [readBE, writeBE, KBytes.leVal_unpack, Nat.mod_eq_of_lt h]

private theorem ofNat_toInt_toNat {seconds : Int64} (h₀ : 0 ≤ seconds.toInt)
    (h₁ : seconds.toInt.toNat < 2 ^ 63) : Int64.ofNat seconds.toInt.toNat = seconds :=
  Int64.toInt_inj.mp ((Int64.toInt_ofNat_of_lt h₁).trans (Int.toNat_of_nonneg h₀))

private theorem withNanoseconds_ok (seconds : Int64) (nanos : Fin 1000000000) :
    withNanoseconds seconds nanos.val = .ok ⟨seconds, nanos⟩ := by
  simp [withNanoseconds, nanos.isLt]

private theorem decode32 (value : Timestamp) (h : value.Fits .timestamp32) :
    decode (0xd6 :: 0xff :: writeBE 4 value.seconds.toInt.toNat) = .ok value := by
  obtain ⟨h₀, h₁, hn⟩ := h
  have hbytes : value.seconds.toInt.toNat < 256 ^ 4 := by omega
  have hsec := ofNat_toInt_toNat h₀ (by omega : value.seconds.toInt.toNat < 2 ^ 63)
  have hn' : (0 : Fin 1000000000) = value.nanoseconds := Fin.ext hn.symm
  rw [decode.eq_3]
  simp [-Int64.toNat_toInt, decodeExtension, List.length_take, length_writeBE, readBE_writeBE hbytes, hsec, hn']

private theorem decode64 (value : Timestamp) (h : value.Fits .timestamp64) :
    decode (0xd7 :: 0xff :: writeBE 8 (value.nanoseconds.val * 2 ^ 34 + value.seconds.toInt.toNat)) =
      .ok value := by
  obtain ⟨h₀, h₁⟩ := h
  let packed := value.nanoseconds.val * 2 ^ 34 + value.seconds.toInt.toNat
  have hn := value.nanoseconds.isLt
  have hsecs : value.seconds.toInt.toNat < 2 ^ 34 := by omega
  have hbytes : packed < 256 ^ 8 := by dsimp [packed]; omega
  have hlow : packed % 2 ^ 34 = value.seconds.toInt.toNat := by
    dsimp only [packed]
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hsecs]
  have hhigh : packed / 2 ^ 34 = value.nanoseconds.val := by
    dsimp only [packed]
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by decide), Nat.div_eq_of_lt hsecs,
      Nat.zero_add]
  have hsec := ofNat_toInt_toNat h₀ (by omega : value.seconds.toInt.toNat < 2 ^ 63)
  rw [decode.eq_4]
  change decodeExtension 8 0xff (writeBE 8 packed) = .ok value
  simp [-Int64.toNat_toInt, decodeExtension, List.length_take, length_writeBE, readBE_writeBE hbytes, hlow, hhigh, hsec,
    withNanoseconds_ok]

private theorem decode96 (value : Timestamp) :
    decode (0xc7 :: 12 :: 0xff ::
      (writeBE 4 value.nanoseconds.val ++ writeBE 8 value.seconds.toUInt64.toNat)) = .ok value := by
  have hn := value.nanoseconds.isLt
  have hbytesNanos : value.nanoseconds.val < 256 ^ 4 := by omega
  have hbytesSecs : value.seconds.toUInt64.toNat < 256 ^ 8 := value.seconds.toUInt64.toNat_lt_size
  have hsec : Int64.ofNat value.seconds.toUInt64.toNat = value.seconds := by
    rw [← UInt64.toInt64_ofNat', UInt64.ofNat_toNat, Int64.toInt64_toUInt64]
  rw [decode.eq_6]
  change decodeExtension 12 0xff _ = _
  simp [decodeExtension, List.length_take, length_writeBE, List.take_left' (length_writeBE 4 _),
    List.drop_left' (length_writeBE 4 _), readBE_writeBE hbytesNanos, readBE_writeBE hbytesSecs,
    hsec, withNanoseconds_ok]

public theorem decode_encode (value : Timestamp) : decode (encode value) = .ok value := by
  by_cases h32 : value.Fits .timestamp32
  · simpa only [encode, canonicalWidth, ite_eq_left h32] using decode32 value h32
  · by_cases h64 : value.Fits .timestamp64
    · simpa only [encode, canonicalWidth, ite_eq_right h32, ite_eq_left h64] using decode64 value h64
    · simpa only [encode, canonicalWidth, ite_eq_right h32, ite_eq_right h64] using decode96 value

public theorem canonicalWidth_spec (value : Timestamp) :
    value.Fits (canonicalWidth value) ∧ ∀ width, value.Fits width →
      (canonicalWidth value).wireBytes ≤ width.wireBytes := by
  unfold canonicalWidth
  split
  · rename_i h32
    exact ⟨h32, by intro width _; cases width <;> decide⟩
  · rename_i h32
    split
    · rename_i h64
      refine ⟨h64, ?_⟩
      intro width h
      cases width
      · exact (h32 h).elim
      · decide
      · decide
    · rename_i h64
      refine ⟨trivial, ?_⟩
      intro width h
      cases width
      · exact (h32 h).elim
      · exact (h64 h).elim
      · decide

public theorem encode_length (value : Timestamp) :
    (encode value).length = (canonicalWidth value).wireBytes := by
  unfold encode
  cases canonicalWidth value <;> simp [Width.wireBytes, length_writeBE]

private theorem readBE_lt (bytes : List UInt8) : readBE bytes < 256 ^ bytes.length := by
  have bound := Nat.mod_lt (KBytes.leVal bytes.reverse)
    (Nat.pow_pos (n := bytes.reverse.length) (by decide : 0 < 256))
  rw [← KBytes.leVal_unpack, KBytes.unpack_leVal, List.length_reverse] at bound
  exact bound

private theorem fromExtension_size {width : Nat} {type : UInt8} {payload : List UInt8}
    {value : Timestamp} (h : decodeExtension width type payload = .ok value) :
    (encode value).length ≤ payload.length + (if width = 12 then 3 else 2) := by
  unfold decodeExtension at h
  split at h
  · contradiction
  split at h
  · contradiction
  rename_i hwidth
  split at h
  · contradiction
  rename_i htake
  simp at hwidth
  have hlen : payload.length = width := by
    simp [List.length_take] at htake
    omega
  rw [encode_length, hlen]
  split at h
  · have hs : readBE payload < 2 ^ 32 := by
      have bound := readBE_lt payload
      rw [hlen] at bound
      exact bound
    have hInt := Int64.toInt_ofNat_of_lt (by omega : readBE payload < 2 ^ 63)
    obtain rfl := Except.ok.inj h
    apply (canonicalWidth_spec _).2 .timestamp32
    exact ⟨by rw [hInt]; omega, by rw [hInt]; omega, rfl⟩
  · unfold withNanoseconds at h
    dsimp only at h
    split at h
    · obtain rfl := Except.ok.inj h
      have hs := Nat.mod_lt (readBE payload) (by decide : 0 < 2 ^ 34)
      have hInt := Int64.toInt_ofNat_of_lt (by omega : readBE payload % 2 ^ 34 < 2 ^ 63)
      apply (canonicalWidth_spec _).2 .timestamp64
      exact ⟨by rw [hInt]; omega, by rw [hInt]; omega⟩
    · contradiction
  · rename_i not4 not8
    have hw := hwidth not4 not8
    rw [hw]
    exact (canonicalWidth_spec value).2 .timestamp96 trivial

public theorem encode_length_le_of_decode {bytes : List UInt8} {value : Timestamp}
    (h : decode bytes = .ok value) : (encode value).length ≤ bytes.length := by
  unfold decode at h
  split at h <;> try contradiction
  all_goals
    simp only [List.length_cons]
    have bound := fromExtension_size h
    split at bound <;> omega

end Silmaril.Proofs.Formats.MessagePack
