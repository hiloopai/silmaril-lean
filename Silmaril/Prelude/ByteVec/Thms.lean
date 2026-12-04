module

public import Silmaril.Prelude.ByteVec.Defs
import Silmaril.Proofs.Prelude.ByteVec.Basic

/-! Laws for the native bit and byte-vector foundation. -/

@[expose] public section

namespace Silmaril

namespace BitVec

theorem ofNatWrap_toNat (width value : Nat) :
    (ofNatWrap width value).toNat = value % 2 ^ width :=
  Proofs.Prelude.ByteVec.BitVec.ofNatWrap_toNat width value

theorem ofNat?_eq_some_iff {width value : Nat} :
    (ofNat? width value).isSome = (value < 2 ^ width) :=
  Proofs.Prelude.ByteVec.BitVec.ofNat?_eq_some_iff

theorem ofNat?_toNat {width value : Nat} {x : BitVec width}
    (h : ofNat? width value = some x) : x.toNat = value :=
  Proofs.Prelude.ByteVec.BitVec.ofNat?_toNat h

theorem castWidth_toNat {n m : Nat} (h : n = m) (x : BitVec n) :
    (castWidth h x).toNat = x.toNat :=
  Proofs.Prelude.ByteVec.BitVec.castWidth_toNat h x

theorem join_toNat {lo hi : Nat} (low : BitVec lo) (high : BitVec hi) :
    (join low high).toNat = high.toNat <<< lo ||| low.toNat :=
  Proofs.Prelude.ByteVec.BitVec.join_toNat low high

theorem slice?_eq_some_iff {n : Nat} {x : BitVec n} {span : Span.Relative} :
    (slice? x span).isSome = span.Fits n :=
  Proofs.Prelude.ByteVec.BitVec.slice?_eq_some_iff

theorem slice_toNat {n : Nat} (x : BitVec n) (span : Span.Relative) (h : span.Fits n) :
    (slice x span h).toNat = x.toNat >>> span.offset % 2 ^ span.length :=
  Proofs.Prelude.ByteVec.BitVec.slice_toNat x span h

end BitVec

namespace ByteVec

theorem ofNatWrap_toNat (n value : Nat) :
    (ofNatWrap n value).toNat = value % 2 ^ (n * 8) :=
  Proofs.Prelude.ByteVec.ByteVec.ofNatWrap_toNat n value

theorem ofNatLT_toNat {n value : Nat} (h : value < 2 ^ (n * 8)) :
    (ofNatLT value h).toNat = value :=
  Proofs.Prelude.ByteVec.ByteVec.ofNatLT_toNat h

theorem ofNat?_eq_some_iff {n value : Nat} :
    (ofNat? n value).isSome = (value < 2 ^ (n * 8)) :=
  Proofs.Prelude.ByteVec.ByteVec.ofNat?_eq_some_iff

theorem ofNat?_toNat {n value : Nat} {x : ByteVec n}
    (h : ofNat? n value = some x) : x.toNat = value :=
  Proofs.Prelude.ByteVec.ByteVec.ofNat?_toNat h

theorem castWidth_toNat {n m : Nat} (h : n = m) (x : ByteVec n) :
    (castWidth h x).toNat = x.toNat :=
  Proofs.Prelude.ByteVec.ByteVec.castWidth_toNat h x

theorem join_toNat {lo hi : Nat} (low : ByteVec lo) (high : ByteVec hi) :
    (join low high).toNat = high.toNat <<< (lo * 8) ||| low.toNat :=
  Proofs.Prelude.ByteVec.ByteVec.join_toNat low high

theorem join_toListLE {lo hi : Nat} (low : ByteVec lo) (high : ByteVec hi) :
    (join low high).toListLE = low.toListLE ++ high.toListLE :=
  Proofs.Prelude.ByteVec.ByteVec.join_toListLE low high

theorem getByte_toListLE {n : Nat} (x : ByteVec n) (i : Fin n) :
    getByte x i = x.toListLE[i.val]'(by
      simp [Silmaril.ByteVec.toListLE, KBytes.length_unpack, i.isLt]) :=
  Proofs.Prelude.ByteVec.ByteVec.getByte_toListLE x i

theorem getByte_toNat {n : Nat} (x : ByteVec n) (i : Fin n) :
    (getByte x i).toNat = x.toNat >>> (8 * i.val) % 2 ^ 8 :=
  Proofs.Prelude.ByteVec.ByteVec.getByte_toNat x i

theorem getByte?_eq_some_iff {n : Nat} (x : ByteVec n) (i : Nat) :
    (getByte? x i).isSome = (i < n) :=
  Proofs.Prelude.ByteVec.ByteVec.getByte?_eq_some_iff x i

theorem slice_toListLE {n : Nat} (x : ByteVec n) (r : Span.Relative)
    (h : r.Fits n) :
    (slice x r h).toListLE = (x.toListLE.drop r.offset).take r.length :=
  Proofs.Prelude.ByteVec.ByteVec.slice_toListLE x r h

theorem slice?_eq_some_iff {n : Nat} {x : ByteVec n} {span : Span.Relative} :
    (slice? x span).isSome = span.Fits n :=
  Proofs.Prelude.ByteVec.ByteVec.slice?_eq_some_iff

theorem slice_toNat {n : Nat} (x : ByteVec n) (span : Span.Relative) (h : span.Fits n) :
    (slice x span h).toNat = x.toNat >>> (8 * span.offset) % 2 ^ (8 * span.length) :=
  Proofs.Prelude.ByteVec.ByteVec.slice_toNat x span h

theorem toListLE_length {n : Nat} (x : ByteVec n) : x.toListLE.length = n :=
  Proofs.Prelude.ByteVec.ByteVec.toListLE_length x

theorem toByteArray_size {n : Nat} (x : ByteVec n) : x.toByteArray.size = n :=
  Proofs.Prelude.ByteVec.ByteVec.toByteArray_size x

theorem ofByteArray?_isSome {n : Nat} (bytes : ByteArray) :
    (ofByteArray? n bytes).isSome = (bytes.size = n) :=
  Proofs.Prelude.ByteVec.ByteVec.ofByteArray?_isSome bytes

theorem ofByteArray_toByteArray {n : Nat} (bytes : ByteArray) (h : bytes.size = n) :
    (ofByteArray n bytes h).toByteArray = bytes :=
  Proofs.Prelude.ByteVec.ByteVec.ofByteArray_toByteArray bytes h

theorem ofByteArray?_toByteArray {n : Nat} (bytes : ByteArray) {x : ByteVec n}
    (h : ofByteArray? n bytes = some x) : x.toByteArray = bytes :=
  Proofs.Prelude.ByteVec.ByteVec.ofByteArray?_toByteArray bytes h

theorem ofByteArray_toByteArray_of_vec {n : Nat} (x : ByteVec n) :
    ofByteArray n x.toByteArray (toByteArray_size x) = x :=
  Proofs.Prelude.ByteVec.ByteVec.ofByteArray_toByteArray_of_vec x

theorem toListLE_ofListLE {n : Nat} (bs : List UInt8) (h : bs.length = n) :
    (ofListLE bs h).toListLE = bs :=
  Proofs.Prelude.ByteVec.ByteVec.toListLE_ofListLE bs h

theorem ofListLE_toListLE {n : Nat} (x : ByteVec n) :
    ofListLE x.toListLE (toListLE_length x) = x :=
  Proofs.Prelude.ByteVec.ByteVec.ofListLE_toListLE x

theorem ofListLE_toNat {n : Nat} (bs : List UInt8) (h : bs.length = n) :
    (ofListLE bs h).toNat = KBytes.leVal bs :=
  Proofs.Prelude.ByteVec.ByteVec.ofListLE_toNat bs h

theorem ofBits?_isSome {width : Nat} (x : BitVec width) :
    (PackedBytes.ofBits? x).isSome = (width % 8 = 0) :=
  Proofs.Prelude.ByteVec.ByteVec.ofBits?_isSome x

theorem ofBits?_spec {width : Nat} (x : BitVec width) {p : PackedBytes}
    (h : PackedBytes.ofBits? x = some p) :
    ∃ hw : width = p.1 * 8, BitVec.cast hw x = p.toBits ∧ p.toBits.toNat = x.toNat :=
  Proofs.Prelude.ByteVec.ByteVec.ofBits?_spec x h

theorem ofBits?_toBits {width : Nat} (x : BitVec width) {p : PackedBytes}
    (h : PackedBytes.ofBits? x = some p) :
    ∃ hw : width = p.1 * 8, BitVec.cast hw x = p.toBits :=
  Proofs.Prelude.ByteVec.ByteVec.ofBits?_toBits x h

theorem ofListLE?_isSome {n : Nat} (bs : List UInt8) :
    (ofListLE? n bs).isSome = (bs.length = n) :=
  Proofs.Prelude.ByteVec.ByteVec.ofListLE?_isSome bs

end ByteVec

namespace PackedBits

theorem width_value (x : PackedBits) : x.value.toNat < 2 ^ x.width :=
  Proofs.Prelude.ByteVec.PackedBits.width_value x

end PackedBits

namespace PackedBytes

theorem byteLength_value (x : PackedBytes) : x.value.toNat < 2 ^ (x.byteLength * 8) :=
  Proofs.Prelude.ByteVec.PackedBytes.byteLength_value x

theorem toListLE_length (x : PackedBytes) : x.toListLE.length = x.byteLength :=
  Proofs.Prelude.ByteVec.PackedBytes.toListLE_length x

end PackedBytes

end Silmaril
