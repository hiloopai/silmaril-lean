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

theorem toListLE_ofListLE {n : Nat} (bs : List UInt8) (h : bs.length = n)
    (payload : KBytes.leVal bs < 2 ^ (n * 8)) :
    (Silmaril.ByteVec.ofListLE bs h payload).toListLE = bs := by
  simp [Silmaril.ByteVec.toListLE, Silmaril.ByteVec.ofListLE, BitVec.toNat_ofNatLT]
  rw [← h]
  exact KBytes.unpack_leVal bs

theorem ofListLE_toNat {n : Nat} (bs : List UInt8) (h : bs.length = n)
    (payload : KBytes.leVal bs < 2 ^ (n * 8)) :
    (Silmaril.ByteVec.ofListLE bs h payload).toNat = KBytes.leVal bs :=
  BitVec.toNat_ofNatLT _ _

theorem ofBits?_isSome {width : Nat} (x : BitVec width) :
    (Silmaril.PackedBytes.ofBits? x).isSome = (width % 8 = 0) := by
  simp [Silmaril.PackedBytes.ofBits?]

theorem ofBits?_toBits {width : Nat} (x : BitVec width) {p : PackedBytes}
    (h : Silmaril.PackedBytes.ofBits? x = some p) : p.toBits.toNat = x.toNat := by
  simp [Silmaril.PackedBytes.ofBits?] at h
  obtain ⟨_, rfl⟩ := h
  rfl

theorem ofListLE?_isSome {n : Nat} (bs : List UInt8) :
    (Silmaril.ByteVec.ofListLE? n bs).isSome =
      (bs.length = n ∧ KBytes.leVal bs < 2 ^ (n * 8)) := by
  by_cases h : bs.length = n <;> simp [Silmaril.ByteVec.ofListLE?, h]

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
