module

public import Silmaril.Prelude.PackedBytes.Defs
public import Silmaril.Prelude.PackedNat.Words.Thms
import Silmaril.Proofs.Prelude.PackedBytes.Basic

/-! # Checked packed byte-array laws -/

@[expose] public section

namespace Silmaril.PackedBytes

variable {n : Nat}

theorem val_lt (x : PackedBytes n) : x.val < 2 ^ (8 * n) := x.toPacked.isLt

@[simp] theorem length_toList (x : PackedBytes n) : x.toList.length = n := by
  change x.toPacked.toListLE.length = n
  rw [PackedNat.length_toListLE]
  omega

@[simp] theorem val_zero : (zero : PackedBytes n).val = 0 := rfl

@[simp] theorem toList_zero : (zero : PackedBytes n).toList = List.replicate n 0 := by
  change (0 : PackedNat (8 * n)).toListLE = List.replicate n 0
  rw [PackedNat.toListLE_zero]
  congr 1
  omega

theorem ofNat?_eq_some_iff (v : Nat) (x : PackedBytes n) :
    ofNat? v = some x ↔ x.val = v := by
  constructor
  · intro h
    rcases Option.map_eq_some_iff.mp h with ⟨p, hp, hpx⟩
    cases hpx
    exact (PackedNat.ofNat?_eq_some_iff _ _).1 hp
  · intro h
    have hp : PackedNat.ofNat? v = some x.toPacked :=
      (PackedNat.ofNat?_eq_some_iff _ _).2 h
    change (PackedNat.ofNat? v).map (fun p => ⟨p⟩) = some x
    rw [Option.map_eq_some_iff]
    exact ⟨x.toPacked, hp, rfl⟩

theorem ofNat?_eq_none_iff (v : Nat) :
    (ofNat? v : Option (PackedBytes n)) = none ↔ 2 ^ (8 * n) ≤ v := by
  simpa [ofNat?] using (PackedNat.ofNat?_eq_none_iff (bits := 8 * n) v)

theorem ofList?_eq_some_iff (bs : List UInt8) (x : PackedBytes n) :
    ofList? bs = some x ↔ bs.length ≤ n ∧ x.val = KBytes.leVal bs := by
  constructor
  · intro h
    rcases Option.map_eq_some_iff.mp h with ⟨p, hp, hpx⟩
    cases hpx
    have hh := (PackedNat.ofListLE?_eq_some_iff _ p).1 hp
    simpa [val] using hh
  · rintro ⟨hl, hv⟩
    have hp : PackedNat.ofListLE? bs = some x.toPacked :=
      (PackedNat.ofListLE?_eq_some_iff _ _).2 ⟨by omega, hv⟩
    change (PackedNat.ofListLE? bs).map (fun p => ⟨p⟩) = some x
    rw [Option.map_eq_some_iff]
    exact ⟨x.toPacked, hp, rfl⟩

theorem ofList?_eq_none_iff (bs : List UInt8) :
    (ofList? bs : Option (PackedBytes n)) = none ↔ n < bs.length := by
  simpa [ofList?] using (PackedNat.ofListLE?_eq_none_iff (bits := 8 * n) bs)

theorem ofListExact?_eq_some_iff (bs : List UInt8) (x : PackedBytes n) :
    ofListExact? bs = some x ↔ bs.length = n ∧ x.val = KBytes.leVal bs := by
  by_cases h : bs.length = n <;> simp [ofListExact?, h, ofList?_eq_some_iff]

theorem ofListExact?_eq_none_iff (bs : List UInt8) :
    (ofListExact? bs : Option (PackedBytes n)) = none ↔ bs.length ≠ n ∨ n < bs.length := by
  by_cases h : bs.length = n <;> simp [ofListExact?, h, ofList?_eq_none_iff]

theorem toList_ofListExact?_of_length {bs : List UInt8} {x : PackedBytes n}
    (h : ofListExact? bs = some x) : x.toList = bs :=
  Proofs.Prelude.PackedBytes.Basic.toList_ofListExact?_of_length h

@[simp] theorem ofListExact?_toList (x : PackedBytes n) :
    ofListExact? x.toList = some x :=
  Proofs.Prelude.PackedBytes.Basic.ofListExact?_toList x

theorem toByteArray_data (x : PackedBytes n) : x.toByteArray.data.toList = x.toList := rfl

theorem ofByteArray?_eq_some_iff (bs : ByteArray) (x : PackedBytes n) :
    ofByteArray? bs = some x ↔ bs.data.toList.length = n ∧ x.val = KBytes.leVal bs.data.toList := by
  simpa [ofByteArray?] using (ofListExact?_eq_some_iff (n := n) bs.data.toList x)

theorem get?_eq_some_iff (x : PackedBytes n) (i : Nat) (b : UInt8) :
    x.get? i = some b ↔ i < n ∧ x.toPacked.getByte i = b := by
  by_cases h : i < n <;> simp [get?, h]

theorem get?_toList (x : PackedBytes n) (i : Nat) : x.toList[i]? = x.get? i := by
  by_cases h : i < n
  · unfold get?
    split
    · rename_i h'
      change x.toPacked.toListLE[i]? = some (x.toPacked.getByte i)
      apply PackedNat.getElem?_toListLE
      have hi : i < (8 * n) / 8 := by omega
      exact hi
    · contradiction
  · simp only [get?, h]
    apply List.getElem?_eq_none
    rw [length_toList]
    omega

theorem get_toList (x : PackedBytes n) (i : Fin n) : x.toList[i.val] = x.get i := by
  change x.toPacked.toListLE[i.val] = x.toPacked.getByte i.val
  apply PackedNat.getElem_toListLE

theorem slice?_eq_none_iff (x : PackedBytes n) (offset length : Nat) :
    x.slice? offset length = none ↔ n < offset + length := by
  by_cases h : offset + length ≤ n <;> simp [slice?, h] <;> omega

theorem get_slice (x : PackedBytes n) (offset length : Nat) (h : offset + length ≤ n)
    (i : Fin length) :
    (x.slice offset length h).get i = x.toPacked.getByte (offset + i.val) :=
  Proofs.Prelude.PackedBytes.Basic.get_slice x offset length h i

theorem toList_join {m : Nat} (x : PackedBytes n) (y : PackedBytes m) :
    (join x y).toList = x.toList ++ y.toList := by
  change KBytes.unpack ((8 * (n + m)) / 8) (PackedNat.join x.toPacked y.toPacked).val =
    KBytes.unpack ((8 * n) / 8) x.toPacked.val ++
      KBytes.unpack ((8 * m) / 8) y.toPacked.val
  simpa [PackedNat.toListLE, Nat.mul_add] using
    (PackedNat.toListLE_join x.toPacked y.toPacked (by omega) (by omega))

theorem get_join {m : Nat} (x : PackedBytes n) (y : PackedBytes m) (i : Nat) :
    (join x y).get? i = if _h : i < n then x.get? i else y.get? (i - n) := by
  change (if i < n + m then some ((PackedNat.join x.toPacked y.toPacked).getByte i) else none) = _
  by_cases h : i < n
  · rw [PackedNat.getByte_join x.toPacked y.toPacked (by omega) i]
    simp [get?, h]
    omega
  · have hn : n ≤ i := by omega
    by_cases hm : i - n < m <;> simp [get?, h, hm, PackedNat.getByte_join] <;> omega

theorem rolling_eq_unpack (k v : Nat) :
    decodeRolling k v = KBytes.unpack k v :=
  Proofs.Prelude.PackedBytes.Basic.rolling_eq_unpack k v

theorem chunked_eq_unpack (chunk chunks v : Nat) :
    decodeChunked chunk chunks v = KBytes.unpack (chunk * chunks) v :=
  Proofs.Prelude.PackedBytes.Basic.chunked_eq_unpack chunk chunks v

end Silmaril.PackedBytes
