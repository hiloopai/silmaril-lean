module

public import Silmaril.Proofs.Machine.BNIL.VeIRRuntimeBase
import all Silmaril.Proofs.Machine.BNIL.VeIRRuntimeBase

@[expose] public section

namespace Silmaril.Proofs.Machine.BNIL.VeIRSound

open Silmaril.Machine.BNIL VeIRCore

/-- Number of bytes preceding a region in the actual flat flag allocation. -/
def regionInitOffset (layout : MemoryLayout) (i : Nat) : Nat :=
  (layout.regions.take i).foldl (fun size r => size + r.size) 0

private theorem regionInitOffset_succ (layout : MemoryLayout) (i : Nat) (r : MemRegion)
    (found : layout.regions[i]? = some r) : regionInitOffset layout (i+1) = regionInitOffset layout i + r.size := by
  obtain ⟨h, eq⟩ := List.getElem?_eq_some_iff.mp found
  rw [regionInitOffset, List.take_succ_eq_append_getElem h, List.foldl_append, eq]
  rfl

private theorem regionInitOffset_mono (layout : MemoryLayout) {i j : Nat} (h : i ≤ j) :
    regionInitOffset layout i ≤ regionInitOffset layout j := by
  induction j with
  | zero =>
    have eq : i = 0 := by omega
    simpa only [eq] using Nat.le_refl (regionInitOffset layout 0)
  | succ j ih =>
    by_cases ie : i = j+1
    · simp [ie]
    · have bound := ih (by omega)
      have step : regionInitOffset layout j ≤ regionInitOffset layout (j+1) := by
        cases found : layout.regions[j]? with
        | none =>
          have h := List.getElem?_eq_none_iff.mp found
          simp [regionInitOffset, List.take_of_length_le h, List.take_of_length_le (show layout.regions.length ≤ j+1 by omega)]
        | some r => rw [regionInitOffset_succ layout j r found]; omega
      exact Nat.le_trans bound step

/-- Two bounded bytes share a flag index exactly when they are the same
    byte of the same allocated region. -/
theorem veir_region_flat_unique (layout : MemoryLayout) (i j : Nat) (r s : MemRegion) (x y : Nat)
    (ri : layout.regions[i]? = some r) (sj : layout.regions[j]? = some s) (xb : x < r.size) (yb : y < s.size) :
    regionInitOffset layout i + x = regionInitOffset layout j + y ↔ i = j ∧ x = y := by
  constructor
  · intro eq
    have earlier (a b : Nat) (p : MemRegion) (u v : Nat)
        (placed : layout.regions[a]? = some p) (ordered : a < b) (inside : u < p.size) :
        regionInitOffset layout a + u < regionInitOffset layout b + v := by
      have monotone := regionInitOffset_mono layout (show a+1 ≤ b by omega)
      rw [regionInitOffset_succ layout a p placed] at monotone
      omega
    rcases Nat.lt_trichotomy i j with lt | e | gt
    · have := earlier i j r x y ri lt xb
      omega
    · exact ⟨e, by rw [e] at eq; omega⟩
    · have := earlier j i s y x sj gt yb
      omega
  · rintro ⟨rfl, rfl⟩
    rfl

private theorem region_addr_bound {layout : MemoryLayout} {r : MemRegion} {i : Nat}
    (valid : layout.valid = true) (found : layout.regions[i]? = some r) : r.base.toNat + r.size ≤ 2^64 := by
  have all := (Bool.and_eq_true_iff.mp valid).1
  have listed : r ∈ layout.regions := List.mem_iff_getElem?.mpr ⟨i, found⟩
  have good := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp all r listed)).2
  simpa only [decide_eq_true_eq] using good

private theorem region_addr_toNat (r : MemRegion) (x : Nat) (ub : r.base.toNat + r.size ≤ 2^64) (xBound : x < r.size) :
    (r.base + x.toUInt64).toNat = r.base.toNat + x := by
  rw [UInt64.toNat_add, veir_toNat_of_lt (show x < 2^64 by omega), Nat.mod_eq_of_lt (by omega)]

private theorem region_contains_byte (r : MemRegion) (x : Nat) (ub : r.base.toNat + r.size ≤ 2^64) (xBound : x < r.size) :
    r.contains (r.base + x.toUInt64) 1 = true := by
  have h := region_addr_toNat r x ub xBound
  have le : r.base ≤ r.base + x.toUInt64 := UInt64.le_iff_toNat_le.mpr (by omega)
  simp only [MemRegion.contains, Bool.and_eq_true, decide_eq_true_eq, le, true_and,
    UInt64.toNat_sub_of_le _ _ le, h]
  omega

/-- Under a valid memory layout, region-relative addresses agree exactly
    when their region and byte offset are the same. No address wraps. -/
theorem veir_region_address_unique (layout : MemoryLayout) (i j : Nat) (r s : MemRegion) (x y : Nat)
    (valid : layout.valid = true)
    (ri : layout.regions[i]? = some r) (sj : layout.regions[j]? = some s) (xb : x < r.size) (yb : y < s.size) :
    r.base + x.toUInt64 = s.base + y.toUInt64 ↔ i = j ∧ x = y := by
  obtain ⟨hi, he⟩ := List.getElem?_eq_some_iff.mp ri
  obtain ⟨hj, hf⟩ := List.getElem?_eq_some_iff.mp sj
  have rb := region_addr_bound valid ri
  have sb := region_addr_bound valid sj
  constructor
  · intro equal
    have rHas := region_contains_byte r x rb xb
    have sHas := region_contains_byte s y sb yb
    have same := veir_unique_region layout (r.base + x.toUInt64) 1 i j valid (by decide) hi hj
      (by simpa only [he] using rHas) (by simpa only [hf, equal] using sHas)
    subst j
    rw [ri] at sj
    cases Option.some.inj sj
    have vals := congrArg UInt64.toNat equal
    rw [region_addr_toNat _ _ rb xb, region_addr_toNat _ _ rb yb] at vals
    exact ⟨rfl, by omega⟩
  · rintro ⟨rfl, rfl⟩
    rw [ri] at sj
    cases Option.some.inj sj
    rfl

/-- A paired data/flag update to one in-bounds byte is exactly the effect
    of inserting that byte into source memory. -/
theorem veir_store_byte_matches (layout : MemoryLayout) (mem : Memory) (st next : VeIRCore.State)
    (region : Nat) (r : MemRegion) (off : Nat) (byte : UInt8)
    (valid : layout.valid = true) (regionAt : layout.regions[region]? = some r) (inside : off < r.size)
    (agrees : MemoryMatches layout mem st)
    (cells : ∀ b j, backingCell next b j =
      if b = .region region ∧ j = off then some byte.toUInt64
      else if b = .byteInit ∧ j = regionInitOffset layout region + off then some 1 else backingCell st b j) :
    MemoryMatches layout (mem.insert (r.base + off.toUInt64) byte) next := by
  intro j s found i h
  change (backingCell next .byteInit (regionInitOffset layout j + i) = _) ∧ _
  have old := agrees j s found i h
  have sameAddr := veir_region_address_unique layout region j r s off i valid regionAt found inside h
  have sameIndex := veir_region_flat_unique layout j region s r i off found regionAt h inside
  by_cases eq : r.base + off.toUInt64 = s.base + i.toUInt64
  · obtain ⟨rfl, rfl⟩ := sameAddr.mp eq
    rw [regionAt] at found
    cases Option.some.inj found
    have flag := cells .byteInit (regionInitOffset layout region + off)
    have data := cells (.region region) off
    have read : (mem.insert (r.base + off.toUInt64) byte)[r.base + off.toUInt64]? = some byte :=
      Std.HashMap.getElem?_insert_self
    simp only [read]
    exact ⟨by simpa using flag, fun b h => by cases Option.some.inj h; simpa using data⟩
  · have flat : regionInitOffset layout j + i ≠ regionInitOffset layout region + off := by
      intro equal
      exact eq (sameAddr.mpr ⟨(sameIndex.mp equal).1.symm, (sameIndex.mp equal).2.symm⟩)
    have dataDifferent : ¬(Buffer.region j = .region region ∧ i = off) := by
      intro both
      exact eq (sameAddr.mpr ⟨(Buffer.region.inj both.1).symm, both.2.symm⟩)
    have flag := cells .byteInit (regionInitOffset layout j + i)
    have bytes := cells (.region j) i
    have otherFlag : Buffer.byteInit ≠ .region region := by simp
    simp only [otherFlag, false_and, ite_false, true_and, flat] at flag
    have otherData : Buffer.region j ≠ .byteInit := by simp
    simp only [dataDifferent, ite_false, otherData, false_and] at bytes
    rw [flag]
    simpa only [Std.HashMap.getElem?_insert, beq_eq_false_iff_ne.mpr eq, Bool.false_eq_true, ite_false, bytes, regionInitOffset] using old

end Silmaril.Proofs.Machine.BNIL.VeIRSound
