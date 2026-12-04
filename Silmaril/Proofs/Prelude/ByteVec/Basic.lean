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

private theorem unpack_mod (k v : Nat) :
    KBytes.unpack k (v % 256 ^ k) = KBytes.unpack k v := by
  induction k generalizing v with
  | zero => rfl
  | succ k ih =>
    simp only [KBytes.unpack]
    have h1 : UInt8.ofNat (v % 256 ^ (k + 1)) = UInt8.ofNat v := by
      apply UInt8.toNat.inj
      have h : v % 256 ^ (k + 1) % 256 = v % 256 := by
        rw [Nat.pow_succ, Nat.mod_mul_left_mod]
      simpa using h
    have h2 : v % 256 ^ (k + 1) / 256 = v / 256 % 256 ^ k := by
      rw [Nat.pow_succ, Nat.mul_comm (256 ^ k) 256, Nat.mod_mul_right_div_self]
    simp [h1, h2, ih]

private theorem drop_unpack : ∀ (k v i : Nat),
    (KBytes.unpack k v).drop i = KBytes.unpack (k - i) (v / 256 ^ i)
  | k, v, 0 => by simp
  | 0, v, i + 1 => by simp [KBytes.unpack]
  | k + 1, v, i + 1 => by
    rw [KBytes.unpack, List.drop_succ_cons, drop_unpack k (v / 256) i,
      Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm (256 ^ i) 256]
    congr 1 <;> omega

private theorem take_unpack : ∀ (k v j : Nat),
    (KBytes.unpack k v).take j = KBytes.unpack (min j k) v
  | k, v, 0 => by simp [KBytes.unpack]
  | 0, v, j + 1 => by simp [KBytes.unpack]
  | k + 1, v, j + 1 => by
    rw [KBytes.unpack, List.take_succ_cons, take_unpack k (v / 256) j,
      Nat.add_min_add_right, KBytes.unpack]

private theorem leVal_append : ∀ (xs ys : List UInt8),
    KBytes.leVal (xs ++ ys) = KBytes.leVal xs + 256 ^ xs.length * KBytes.leVal ys
  | [], ys => by simp [KBytes.leVal]
  | x :: xs, ys => by
    simp only [List.cons_append, KBytes.leVal, leVal_append xs ys, List.length_cons, Nat.pow_succ]
    rw [Nat.mul_add, Nat.mul_comm (256 ^ xs.length) 256, Nat.mul_assoc]
    omega

private theorem leVal_inj {xs ys : List UInt8} (hl : xs.length = ys.length)
    (h : KBytes.leVal xs = KBytes.leVal ys) : xs = ys := by
  rw [← KBytes.unpack_leVal xs, ← KBytes.unpack_leVal ys, hl, h]

theorem ofNatWrap_toNat (n value : Nat) :
    (Silmaril.ByteVec.ofNatWrap n value).toNat = value % 2 ^ (n * 8) := by
  simp [Silmaril.ByteVec.ofNatWrap, BitVec.toNat_ofNat]

private theorem getElem?_unpack : ∀ (k v j : Nat),
    (KBytes.unpack k v)[j]? =
      if j < k then some (UInt8.ofNat (v / 256 ^ j)) else none
  | 0, _, _ => by simp [KBytes.unpack]
  | k + 1, v, 0 => by simp [KBytes.unpack]
  | k + 1, v, j + 1 => by
    simp only [KBytes.unpack, List.getElem?_cons_succ]
    rw [getElem?_unpack k (v / 256) j]
    simp only [Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm (256 ^ j) 256]
    simp only [Nat.mul_comm 256 (256 ^ j)]
    split <;> split <;> first | rfl | omega

private theorem getElem_unpack (k v j : Nat)
    (h : j < (KBytes.unpack k v).length) :
    (KBytes.unpack k v)[j] = UInt8.ofNat (v / 256 ^ j) := by
  have he := getElem?_unpack k v j
  rw [List.getElem?_eq_getElem h] at he
  have hk : j < k := by simpa [KBytes.length_unpack] using h
  simp [hk] at he
  exact he

theorem ofNatLT_toNat {n value : Nat} (h : value < 2 ^ (n * 8)) :
    (Silmaril.ByteVec.ofNatLT value h).toNat = value :=
  BitVec.toNat_ofNatLT value h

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

theorem join_toListLE {lo hi : Nat} (low : ByteVec lo) (high : ByteVec hi) :
    (Silmaril.ByteVec.join low high).toListLE = low.toListLE ++ high.toListLE := by
  apply leVal_inj
  · simp [Silmaril.ByteVec.toListLE, KBytes.length_unpack]
  · rw [Silmaril.ByteVec.toListLE, KBytes.leVal_unpack]
    rw [leVal_append]
    simp only [Silmaril.ByteVec.toListLE, KBytes.leVal_unpack]
    have hlow : low.toNat < 2 ^ (lo * 8) := low.isLt
    have hnum : (Silmaril.ByteVec.join low high).toNat =
        low.toNat + 2 ^ (lo * 8) * high.toNat := by
      rw [join_toNat, Nat.shiftLeft_eq, Nat.mul_comm]
      rw [← Nat.two_pow_add_eq_or_of_lt hlow high.toNat]
      omega
    have hlow' : low.toNat < 256 ^ lo := by
      simpa [powBytes lo] using hlow
    have hhigh' : high.toNat < 256 ^ hi := by
      simpa [powBytes hi] using high.isLt
    have hj : (Silmaril.ByteVec.join low high).toNat < 256 ^ (lo + hi) := by
      simpa [powBytes (lo + hi)] using (Silmaril.ByteVec.join low high).isLt
    rw [Nat.mod_eq_of_lt hj, Nat.mod_eq_of_lt hlow', Nat.mod_eq_of_lt hhigh']
    simp [KBytes.length_unpack, hnum, powBytes lo]

theorem slice_toListLE {n : Nat} (x : ByteVec n) (r : Span.Relative)
    (h : r.Fits n) :
    (Silmaril.ByteVec.slice x r h).toListLE =
      (x.toListLE.drop r.offset).take r.length := by
  rw [Silmaril.ByteVec.toListLE, Silmaril.ByteVec.toListLE,
    Silmaril.ByteVec.slice]
  rw [BitVec.toNat_cast, BitVec.extractLsb'_toNat]
  have hr : r.offset + r.length ≤ n := h
  have hrest : r.length ≤ n - r.offset := by omega
  rw [drop_unpack,
    take_unpack]
  simp only [Nat.min_eq_left hrest]
  rw [Nat.shiftRight_eq_div_pow, powBytesRev r.length]
  rw [unpack_mod]
  congr 1
  have hp : 2 ^ (8 * r.offset) = 256 ^ r.offset := powBytesRev r.offset
  rw [hp]

theorem getByte_toListLE {n : Nat} (x : ByteVec n) (i : Fin n) :
    Silmaril.ByteVec.getByte x i =
      x.toListLE[i.val]'(by simp [Silmaril.ByteVec.toListLE, KBytes.length_unpack, i.isLt]) := by
  have hi : i.val < (KBytes.unpack n x.toNat).length := by
    simp [KBytes.length_unpack, i.isLt]
  apply UInt8.toNat.inj
  change (Silmaril.ByteVec.getByte x i).toNat =
    ((KBytes.unpack n x.toNat)[i.val]'hi).toNat
  rw [getElem_unpack _ _ _ hi]
  simp [Silmaril.ByteVec.getByte, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, powBytesRev i.val]


theorem getByte_toNat {n : Nat} (x : ByteVec n) (i : Fin n) :
    (Silmaril.ByteVec.getByte x i).toNat = x.toNat >>> (8 * i.val) % 2 ^ 8 := by
  simp [Silmaril.ByteVec.getByte, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, powBytesRev i.val]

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
