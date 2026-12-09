module

public import Silmaril.Elf.CAbi.Records.Dynamic.Defs
import Silmaril.Prelude.Bytes.Thms
import Init.Omega

public section

namespace Silmaril.Proofs.Elf.CAbi.Records

open Silmaril.Elf.CAbi.Records
open Silmaril.KBytes (unpack leVal)

/-! ## Bounded little-endian reads -/

private theorem shift_add_lt {a b k m : Nat} (ha : a < 2 ^ k) (hb : b < 2 ^ m) :
    a + (b <<< k) < 2 ^ (k + m) := by
  rw [Nat.shiftLeft_eq, Nat.pow_add]
  have h1 : b * 2 ^ k + 2 ^ k ≤ 2 ^ m * 2 ^ k := by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hb
  rw [Nat.mul_comm (2 ^ k) (2 ^ m)]
  omega

/-- Every `read` of `w` bytes is below `2 ^ (8 * w)`, whatever the tree. -/
theorem read_lt : ∀ (t : KBytes) (off w : Nat), t.read off w < 2 ^ (8 * w)
  | .leaf _ v, off, w => by
    simp only [KBytes.read]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
  | .node _ l r, off, w => by
    simp only [KBytes.read]
    split
    · exact read_lt l off w
    · split
      · exact read_lt r _ w
      · have h := shift_add_lt (read_lt l off (l.len - off)) (read_lt r 0 (w - (l.len - off)))
        have hw : 8 * (l.len - off) + 8 * (w - (l.len - off)) = 8 * w := by omega
        rw [hw] at h; exact h

theorem readU64_map_toNat (bytes : Bytes) (off : Nat) :
    (Wire.readU64 bytes off).map UInt64.toNat = bytes.readLE off 8 := by
  unfold Wire.readU64 KBytes.readLE
  split
  · simp only [Option.map_some, Option.some.injEq]
    exact UInt64.toNat_ofNat_of_lt (read_lt bytes off 8)
  · rfl

theorem readI64_map_toNat (bytes : Bytes) (off : Nat) :
    (Wire.readI64 bytes off).map (fun v => v.toUInt64.toNat) = bytes.readLE off 8 := by
  rw [← readU64_map_toNat]
  unfold Wire.readI64
  cases Wire.readU64 bytes off <;> rfl

theorem readLE_some_le {bytes : Bytes} {off w v : Nat} (h : bytes.readLE off w = some v) :
    off + w ≤ bytes.len := by
  unfold KBytes.readLE at h
  split at h
  · assumption
  · cases h

theorem readU64_some_le {bytes : Bytes} {off : Nat} {v : UInt64}
    (h : Wire.readU64 bytes off = some v) : off + 8 ≤ bytes.len := by
  have h2 := readU64_map_toNat bytes off
  rw [h] at h2
  exact readLE_some_le h2.symm

theorem readU64_none_of_lt {bytes : Bytes} {off : Nat} (h : bytes.len < off + 8) :
    Wire.readU64 bytes off = none := by
  unfold Wire.readU64 KBytes.readLE
  rw [ite_eq_right (by omega)]
  rfl

/-- A `u64` window found in the byte list reads back exactly. -/
theorem readU64_of_toList {bytes : Bytes} (hw : bytes.wf = true) {xs ys : List UInt8}
    {x : UInt64} (h : bytes.toList = xs ++ unpack 8 x.toNat ++ ys) :
    Wire.readU64 bytes xs.length = some x := by
  unfold Wire.readU64
  rw [KBytes.readLE_eq bytes hw, h]
  have hlen : (unpack 8 x.toNat).length = 8 := KBytes.length_unpack 8 _
  simp only [List.length_append, hlen]
  rw [ite_eq_left (by omega)]
  simp only [Option.map_some, List.append_assoc, List.drop_left]
  rw [List.take_left' hlen, KBytes.leVal_unpack]
  have hx : x.toNat < 256 ^ 8 := UInt64.toNat_lt x
  rw [Nat.mod_eq_of_lt hx]
  simp

theorem toList_u64 (x : UInt64) : (Wire.u64 x).toList = unpack 8 x.toNat := rfl

theorem toList_i64 (x : Int64) : (Wire.i64 x).toList = unpack 8 x.toUInt64.toNat := rfl

/-! ## `Elf64_Dyn` codec -/

theorem dyn_toList_encode (d : Elf64_Dyn) :
    (Elf64_Dyn.encode d).toList = unpack 8 d.d_tag.toUInt64.toNat ++ unpack 8 d.d_un.toNat :=
  rfl

theorem dyn_wf_encode (d : Elf64_Dyn) : (Elf64_Dyn.encode d).wf = true := by
  simp [Elf64_Dyn.encode, Wire.i64, Wire.u64, Wire.field, HAppend.hAppend, Append.append,
    KBytes.append, KBytes.wf, KBytes.len]

/-- An encoded entry found anywhere in a well-formed buffer decodes at its offset. -/
theorem dyn_decode_of_toList {bytes : Bytes} (hw : bytes.wf = true) {xs ys : List UInt8}
    {d : Elf64_Dyn} (h : bytes.toList = xs ++ (Elf64_Dyn.encode d).toList ++ ys) :
    Elf64_Dyn.decode bytes xs.length = some d := by
  rw [dyn_toList_encode] at h
  have h1 : Wire.readU64 bytes xs.length = some d.d_tag.toUInt64 :=
    readU64_of_toList hw (ys := unpack 8 d.d_un.toNat ++ ys) (by rw [h]; simp)
  have hlen : (xs ++ unpack 8 d.d_tag.toUInt64.toNat).length = xs.length + 8 := by
    simp [KBytes.length_unpack]
  have h2 : Wire.readU64 bytes (xs.length + 8) = some d.d_un := by
    rw [← hlen]; exact readU64_of_toList hw (ys := ys) (by rw [h]; simp)
  simp only [Elf64_Dyn.decode, Wire.readI64, h1, h2, Option.map_some]
  rfl

theorem dyn_decode_encode (d : Elf64_Dyn) : Elf64_Dyn.decode (Elf64_Dyn.encode d) 0 = some d :=
  dyn_decode_of_toList (xs := []) (ys := []) (dyn_wf_encode d) (by simp)

theorem dyn_decode_some_le {bytes : Bytes} {off : Nat} {d : Elf64_Dyn}
    (h : Elf64_Dyn.decode bytes off = some d) : off + Elf64_Dyn.byteSize ≤ bytes.len := by
  unfold Elf64_Dyn.decode at h
  cases h2 : Wire.readU64 bytes (off + 8) with
  | none => simp [h2] at h
  | some v => have := readU64_some_le h2; simp only [Elf64_Dyn.byteSize]; omega

theorem dyn_decode_none_of_lt {bytes : Bytes} {off : Nat}
    (h : bytes.len < off + Elf64_Dyn.byteSize) : Elf64_Dyn.decode bytes off = none := by
  cases hd : Elf64_Dyn.decode bytes off with
  | none => rfl
  | some d => have := dyn_decode_some_le hd; omega

/-! ## Table entries -/

theorem readTableEntry_some {α : Type} {decode : Bytes → Nat → Option α} {stride : Nat}
    {bytes : Bytes} {base byteLength index : Nat} {a : α}
    (h : readTableEntry decode stride bytes base byteLength index = some a) :
    base + byteLength ≤ bytes.len ∧ byteLength % stride = 0 ∧ index < byteLength / stride ∧
      decode bytes (base + index * stride) = some a := by
  unfold readTableEntry at h
  by_cases hg : base + byteLength ≤ bytes.len ∧ byteLength % stride = 0 ∧
      index < byteLength / stride
  · simp only [hg, guard] at h
    exact ⟨hg.1, hg.2.1, hg.2.2, h⟩
  · simp only [hg, guard] at h
    cases h

/-! ## Known tags -/

theorem dynTag_ofRaw_raw (t : DynTag) : DynTag.ofRaw t.raw = some t := by
  cases t <;> decide

theorem dynTag_raw_of_ofRaw {tag : Int64} {t : DynTag} (h : DynTag.ofRaw tag = some t) :
    t.raw = tag := by
  unfold DynTag.ofRaw at h
  have := List.find?_some h
  simpa using this

theorem dyn_toRaw_classify (d : Elf64_Dyn) : d.classify.toRaw = d := by
  unfold Elf64_Dyn.classify
  split
  · next t h => simp [DynEntry.toRaw, dynTag_raw_of_ofRaw h]
  · rfl

theorem dyn_classify_known (t : DynTag) (u : UInt64) :
    (⟨t.raw, u⟩ : Elf64_Dyn).classify = .known t u := by
  simp [Elf64_Dyn.classify, dynTag_ofRaw_raw]

theorem dyn_classify_toRaw (e : DynEntry) (h : ∀ d, e = .other d → DynTag.ofRaw d.d_tag = none) :
    e.toRaw.classify = e := by
  cases e with
  | known t u => exact dyn_classify_known t u
  | other d => simp [DynEntry.toRaw, Elf64_Dyn.classify, h d rfl]

theorem dyn_gabiValue_val {d : Elf64_Dyn} {v : UInt64} (h : d.gabiValue = some (.val v)) :
    v = d.d_un := by
  unfold Elf64_Dyn.gabiValue at h
  split at h
  · cases h
  · split at h <;> simp_all [Elf64_Dyn.d_val]

theorem dyn_gabiValue_ptr {d : Elf64_Dyn} {p : DynPtr} (h : d.gabiValue = some (.ptr p)) :
    p.fileAddr = d.d_un := by
  unfold Elf64_Dyn.gabiValue at h
  split at h
  · cases h
  · split at h <;> (try cases h) <;> rfl

end Silmaril.Proofs.Elf.CAbi.Records
