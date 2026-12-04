module

public import Silmaril.Prelude.ByteVec.Defs
public import Silmaril.Prelude.Bytes.Digits.Thms
import Init.Omega

/-! Proofs for the native bit and byte-vector foundation. -/

@[expose] public section

namespace Silmaril.Proofs.Prelude.ByteVec

open Silmaril

namespace BitVec

theorem ofNatWrap_toNat (width value : Nat) :
    (Silmaril.BitVec.ofNatWrap width value).toNat = value % 2 ^ width := by
  simp [Silmaril.BitVec.ofNatWrap, BitVec.toNat_ofNat]

theorem ofNat?_eq_some_iff {width value : Nat} :
    (Silmaril.BitVec.ofNat? width value).isSome = (value < 2 ^ width) := by
  simp [Silmaril.BitVec.ofNat?]

theorem ofNat?_toNat {width value : Nat} {x : BitVec width}
    (h : Silmaril.BitVec.ofNat? width value = some x) : x.toNat = value := by
  simp [Silmaril.BitVec.ofNat?] at h
  obtain ⟨_, hx⟩ := h
  rw [← hx]
  exact BitVec.toNat_ofNatLT _ _

theorem castWidth_toNat {n m : Nat} (h : n = m) (x : BitVec n) :
    (Silmaril.BitVec.castWidth h x).toNat = x.toNat :=
  BitVec.toNat_cast h x

theorem join_toNat {lo hi : Nat} (low : BitVec lo) (high : BitVec hi) :
    (Silmaril.BitVec.join low high).toNat = high.toNat <<< lo ||| low.toNat := by
  simp [Silmaril.BitVec.join, BitVec.toNat_append]

theorem slice?_eq_some_iff {n : Nat} {x : BitVec n} {span : Span.Relative} :
    (Silmaril.BitVec.slice? x span).isSome = span.Fits n := by
  simp [Silmaril.BitVec.slice?]

theorem slice_toNat {n : Nat} (x : BitVec n) (span : Span.Relative) (h : span.Fits n) :
    (Silmaril.BitVec.slice x span h).toNat = x.toNat >>> span.offset % 2 ^ span.length := by
  simp [Silmaril.BitVec.slice, BitVec.extractLsb'_toNat]

end BitVec

namespace ByteVec

private theorem powBytes (n : Nat) : 2 ^ (n * 8) = 256 ^ n := by
  rw [Nat.mul_comm, Nat.pow_mul]

private theorem powBytesRev (n : Nat) : 2 ^ (8 * n) = 256 ^ n := by
  rw [Nat.pow_mul]

theorem ofNatWrap_toNat (n value : Nat) :
    (Silmaril.ByteVec.ofNatWrap n value).toNat = value % 2 ^ (n * 8) := by
  simp [Silmaril.ByteVec.ofNatWrap, BitVec.toNat_ofNat]

theorem ofNat?_eq_some_iff {n value : Nat} :
    (Silmaril.ByteVec.ofNat? n value).isSome = (value < 2 ^ (n * 8)) := by
  simp [Silmaril.ByteVec.ofNat?]

theorem ofNat?_toNat {n value : Nat} {x : ByteVec n}
    (h : Silmaril.ByteVec.ofNat? n value = some x) : x.toNat = value := by
  simp [Silmaril.ByteVec.ofNat?] at h
  obtain ⟨_, hx⟩ := h
  rw [← hx]
  exact BitVec.toNat_ofNatLT _ _

theorem castWidth_toNat {n m : Nat} (h : n = m) (x : ByteVec n) :
    (Silmaril.ByteVec.castWidth h x).toNat = x.toNat := by
  apply BitVec.toNat_cast

theorem join_toNat {lo hi : Nat} (low : ByteVec lo) (high : ByteVec hi) :
    (Silmaril.ByteVec.join low high).toNat = high.toNat <<< (lo * 8) ||| low.toNat := by
  simpa [Silmaril.ByteVec.join, Nat.mul_add, Nat.add_mul] using
    (BitVec.join_toNat low high)

theorem getByte_toNat {n : Nat} (x : ByteVec n) (i : Fin n) :
    (Silmaril.ByteVec.getByte x i).toNat = x.toNat >>> (8 * i.val) % 2 ^ 8 := by
  simp [Silmaril.ByteVec.getByte, BitVec.extractLsb'_toNat]

theorem getByte?_eq_some_iff {n : Nat} (x : ByteVec n) (i : Nat) :
    (Silmaril.ByteVec.getByte? x i).isSome = (i < n) := by
  simp [Silmaril.ByteVec.getByte?]

theorem slice?_eq_some_iff {n : Nat} {x : ByteVec n} {span : Span.Relative} :
    (Silmaril.ByteVec.slice? x span).isSome = span.Fits n := by
  simp [Silmaril.ByteVec.slice?]

theorem slice_toNat {n : Nat} (x : ByteVec n) (span : Span.Relative) (h : span.Fits n) :
    (Silmaril.ByteVec.slice x span h).toNat = x.toNat >>> (8 * span.offset) % 2 ^ (8 * span.length) := by
  simp [Silmaril.ByteVec.slice, BitVec.extractLsb'_toNat]

theorem toListLE_length {n : Nat} (x : ByteVec n) : x.toListLE.length = n := by
  simp [Silmaril.ByteVec.toListLE, KBytes.length_unpack]

theorem toByteArray_size {n : Nat} (x : ByteVec n) : x.toByteArray.size = n := by
  simp [Silmaril.ByteVec.toByteArray, ByteArray.size, Silmaril.ByteVec.toListLE,
    KBytes.length_unpack]

theorem leVal_lt_pow (bs : List UInt8) :
    KBytes.leVal bs < 2 ^ (8 * bs.length) := by
  have hmod : KBytes.leVal bs = KBytes.leVal bs % 256 ^ bs.length := by
    rw [← KBytes.leVal_unpack bs.length (KBytes.leVal bs)]
    rw [KBytes.unpack_leVal]
  rw [hmod, ← powBytesRev bs.length]
  exact Nat.mod_lt _ (Nat.two_pow_pos _)

theorem toListLE_ofListLE {n : Nat} (bs : List UInt8) (h : bs.length = n) :
    (Silmaril.ByteVec.ofListLE bs h).toListLE = bs := by
  simp [Silmaril.ByteVec.toListLE, Silmaril.ByteVec.ofListLE, BitVec.toNat_ofNat]
  rw [powBytes n]
  have hv := leVal_lt_pow bs
  rw [h] at hv
  have hv' : KBytes.leVal bs < 256 ^ n := by
    rw [powBytesRev n] at hv
    exact hv
  rw [Nat.mod_eq_of_lt hv']
  simpa [h] using KBytes.unpack_leVal bs

theorem ofListLE_toNat {n : Nat} (bs : List UInt8) (h : bs.length = n) :
    (Silmaril.ByteVec.ofListLE bs h).toNat = KBytes.leVal bs := by
  rw [Silmaril.ByteVec.ofListLE, BitVec.toNat_ofNat]
  rw [powBytes n]
  apply Nat.mod_eq_of_lt
  have hv := leVal_lt_pow bs
  rw [h] at hv
  rw [powBytesRev n] at hv
  exact hv

theorem ofListLE_toListLE {n : Nat} (x : ByteVec n) :
    Silmaril.ByteVec.ofListLE x.toListLE (toListLE_length x) = x := by
  apply BitVec.eq_of_toNat_eq
  rw [ofListLE_toNat, Silmaril.ByteVec.toListLE]
  rw [KBytes.leVal_unpack]
  apply Nat.mod_eq_of_lt
  simpa [powBytes n] using x.isLt

theorem ofByteArray?_isSome {n : Nat} (bytes : ByteArray) :
    (Silmaril.ByteVec.ofByteArray? n bytes).isSome = (bytes.size = n) := by
  simp [Silmaril.ByteVec.ofByteArray?]

theorem ofByteArray_toByteArray {n : Nat} (bytes : ByteArray) (h : bytes.size = n) :
    (Silmaril.ByteVec.ofByteArray n bytes h).toByteArray = bytes := by
  apply ByteArray.ext
  apply Array.toList_inj.mp
  change (Silmaril.ByteVec.ofListLE bytes.data.toList _).toListLE = bytes.data.toList
  apply toListLE_ofListLE

theorem ofByteArray?_toByteArray {n : Nat} (bytes : ByteArray) {x : ByteVec n}
    (h : Silmaril.ByteVec.ofByteArray? n bytes = some x) : x.toByteArray = bytes := by
  simp [Silmaril.ByteVec.ofByteArray?] at h
  obtain ⟨_, rfl⟩ := h
  exact ofByteArray_toByteArray bytes (by assumption)

theorem ofByteArray_toByteArray_of_vec {n : Nat} (x : ByteVec n) :
    Silmaril.ByteVec.ofByteArray n x.toByteArray (toByteArray_size x) = x := by
  apply BitVec.eq_of_toNat_eq
  rw [Silmaril.ByteVec.ofByteArray, ofListLE_toNat]
  simp [Silmaril.ByteVec.toByteArray, Silmaril.ByteVec.toListLE, KBytes.leVal_unpack]
  exact Nat.mod_eq_of_lt (by simpa [powBytes n] using x.isLt)

theorem ofBits?_isSome {width : Nat} (x : BitVec width) :
    (Silmaril.PackedBytes.ofBits? x).isSome = (width % 8 = 0) := by
  simp [Silmaril.PackedBytes.ofBits?]

theorem ofBits?_spec {width : Nat} (x : BitVec width) {p : PackedBytes}
    (h : Silmaril.PackedBytes.ofBits? x = some p) :
    ∃ hw : width = p.1 * 8, BitVec.cast hw x = p.toBits ∧ p.toBits.toNat = x.toNat := by
  simp [Silmaril.PackedBytes.ofBits?] at h
  obtain ⟨hw, rfl⟩ := h
  have heq : width = width / 8 * 8 := by omega
  refine ⟨heq, ?_, ?_⟩
  · apply BitVec.eq_of_toNat_eq
    simp [Silmaril.PackedBytes.toBits, BitVec.toNat_cast]
  · simp [Silmaril.PackedBytes.toBits, BitVec.toNat_cast]

theorem ofBits?_toBits {width : Nat} (x : BitVec width) {p : PackedBytes}
    (h : Silmaril.PackedBytes.ofBits? x = some p) :
    ∃ hw : width = p.1 * 8, BitVec.cast hw x = p.toBits := by
  obtain ⟨hw, hx, _⟩ := ofBits?_spec x h
  exact ⟨hw, hx⟩

theorem ofListLE?_isSome {n : Nat} (bs : List UInt8) :
    (Silmaril.ByteVec.ofListLE? n bs).isSome = (bs.length = n) := by
  simp [Silmaril.ByteVec.ofListLE?]

end ByteVec

namespace PackedBits

theorem width_value (x : PackedBits) : x.value.toNat < 2 ^ x.width :=
  x.value.isLt

end PackedBits

namespace PackedBytes

theorem byteLength_value (x : PackedBytes) : x.value.toNat < 2 ^ (x.byteLength * 8) :=
  x.value.isLt

theorem toListLE_length (x : PackedBytes) : x.toListLE.length = x.byteLength :=
  ByteVec.toListLE_length x.value

end PackedBytes

end Silmaril.Proofs.Prelude.ByteVec
