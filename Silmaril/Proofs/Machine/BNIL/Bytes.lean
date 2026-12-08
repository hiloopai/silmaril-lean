module

public import Silmaril.Proofs.Machine.BNIL.VeIRSound
public import Silmaril.Proofs.Machine.BNIL.Plan

@[expose] public section

namespace Silmaril.Proofs.Machine.BNIL.Simulation

open Silmaril.Machine.BNIL VeIRCore VeIR.Plan

/-- Byte cells in the shared i64 arena, in snapshot order. -/
def BytesAt (h : Heap) (byteBase : Nat) (layout : MemoryLayout) (mem : Memory) : Prop :=
  ∀ i b, (expectedSnapshot layout mem)[i]? = some b →
    h (byteBase + i) = some (VeIRSound.snapshotWord b)

/-- Search whole regions, accumulating their sizes in declaration order. An
    access spanning two adjacent regions is rejected even if no byte is missing. -/
def flatIndexAt (rs : List MemRegion) (addr : UInt64) (width before : Nat) : Option Nat :=
  match rs with
  | [] => none
  | r :: rs =>
    if r.contains addr width then some (before + (addr - r.base).toNat)
    else flatIndexAt rs addr width (before + r.size)

def flatIndex (layout : MemoryLayout) (addr : UInt64) (width : Nat) : Option Nat :=
  flatIndexAt layout.regions addr width 0

theorem flatIndexAt_isSome (rs : List MemRegion) (addr : UInt64) (width before : Nat) :
    (flatIndexAt rs addr width before).isSome = rs.any (·.contains addr width) := by
  induction rs generalizing before with
  | nil => rfl
  | cons r rs ih =>
    cases h : r.contains addr width <;> simp [flatIndexAt, h, ih]

theorem flatIndex_isSome (layout : MemoryLayout) (addr : UInt64) (width : Nat) :
    (flatIndex layout addr width).isSome = layout.contains addr width :=
  flatIndexAt_isSome layout.regions addr width 0

theorem totalSize_eq_sum (layout : MemoryLayout) :
    layout.totalSize = (layout.regions.map MemRegion.size).sum := by
  rw [MemoryLayout.totalSize, List.sum_eq_foldl, List.foldl_map]

theorem flatIndexAt_bound {rs : List MemRegion} {addr : UInt64} {width before idx : Nat}
    (found : flatIndexAt rs addr width before = some idx) :
    before ≤ idx ∧ idx + width ≤ before + (rs.map MemRegion.size).sum := by
  induction rs generalizing before with
  | nil => contradiction
  | cons r rs ih =>
    rw [flatIndexAt] at found
    simp only [List.map_cons, List.sum_cons]
    split at found
    · rename_i hr
      simp only [MemRegion.contains, Bool.and_eq_true, decide_eq_true_eq] at hr
      have := Option.some.inj found
      omega
    · have := ih found
      omega

theorem flatIndex_bound {layout : MemoryLayout} {addr : UInt64} {width idx : Nat}
    (found : flatIndex layout addr width = some idx) :
    idx + width ≤ layout.totalSize := by
  rw [totalSize_eq_sum]
  simpa only [Nat.zero_add] using (flatIndexAt_bound found).2

/-- The offsets in a snapshot name distinct source addresses even for an
    unsorted layout and for a region ending exactly at the address-space limit. -/
def byteAddresses (rs : List MemRegion) : List UInt64 :=
  rs.flatMap fun r => (List.range r.size).map fun i => r.base + i.toUInt64

theorem expectedSnapshot_eq_map (layout : MemoryLayout) (mem : Memory) :
    expectedSnapshot layout mem = (byteAddresses layout.regions).map fun addr => mem[addr]? := by
  simp only [expectedSnapshot, byteAddresses, List.map_flatMap, List.map_map, Function.comp_def]

theorem byteAddresses_length (rs : List MemRegion) :
    (byteAddresses rs).length = (rs.map MemRegion.size).sum := by
  simp [byteAddresses, List.length_flatMap]

theorem expectedSnapshot_length (layout : MemoryLayout) (mem : Memory) :
    (expectedSnapshot layout mem).length = layout.totalSize := by
  rw [expectedSnapshot_eq_map, List.length_map, byteAddresses_length, totalSize_eq_sum]

theorem snapshot_empty (layout : MemoryLayout) :
    expectedSnapshot layout {} = List.replicate layout.totalSize none := by
  rw [expectedSnapshot_eq_map]
  simp only [Std.HashMap.getElem?_empty, List.map_const', byteAddresses_length, totalSize_eq_sum]

private theorem offset_nat (base : UInt64) (i : Nat) (h : base.toNat + i < 2^64) :
    (base + i.toUInt64).toNat = base.toNat + i := by
  change (base + UInt64.ofNat i).toNat = _
  rw [UInt64.toNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (show i < 2^64 by omega),
    Nat.mod_eq_of_lt h]

private theorem regions_pairwise (layout : MemoryLayout) (valid : layout.valid = true) :
    layout.regions.Pairwise fun r s =>
      r.base.toNat + r.size ≤ s.base.toNat ∨ s.base.toNat + s.size ≤ r.base.toNat := by
  refine List.pairwise_iff_getElem.mpr ?_
  intro i j hi hj hij
  have zi : (layout.regions[i], i) ∈ layout.regions.zipIdx := by
    apply List.mem_iff_getElem?.mpr
    exact ⟨i, by simp [List.getElem?_zipIdx, List.getElem?_eq_getElem hi]⟩
  have dj : layout.regions[j] ∈ layout.regions.drop (i + 1) := by
    apply List.mem_iff_getElem?.mpr
    exact ⟨j - (i + 1), by
      rw [List.getElem?_drop, show i + 1 + (j - (i + 1)) = j by omega,
        List.getElem?_eq_getElem hj]⟩
  have checks := (Bool.and_eq_true_iff.mp valid).2
  simpa only [Bool.or_eq_true, decide_eq_true_eq] using
    List.all_eq_true.mp (List.all_eq_true.mp checks _ zi) _ dj

theorem regions_bounded {layout : MemoryLayout} (valid : layout.valid = true)
    {r : MemRegion} (mem : r ∈ layout.regions) : r.base.toNat + r.size ≤ 2^64 := by
  have h := List.all_eq_true.mp (Bool.and_eq_true_iff.mp valid).1 _ mem
  exact of_decide_eq_true (Bool.and_eq_true_iff.mp h).2

theorem byteAddresses_nodup {layout : MemoryLayout} (valid : layout.valid = true) :
    (byteAddresses layout.regions).Nodup := by
  have pairwise := regions_pairwise layout valid
  have bounded : ∀ r ∈ layout.regions, r.base.toNat + r.size ≤ 2^64 :=
    fun _ h => regions_bounded valid h
  generalize layout.regions = rs at pairwise bounded ⊢
  induction rs with
  | nil => exact List.nodup_nil
  | cons r rs ih =>
    rw [List.pairwise_cons] at pairwise
    have hr := bounded r List.mem_cons_self
    rw [byteAddresses, List.flatMap_cons, List.nodup_append]
    refine ⟨?_, ih pairwise.2 (fun s hs => bounded s (List.mem_cons_of_mem _ hs)), ?_⟩
    · refine List.pairwise_iff_getElem.mpr ?_
      intro i j hi hj hij eq
      simp only [List.length_map, List.length_range] at hi hj
      simp only [List.getElem_map, List.getElem_range] at eq
      have h := congrArg UInt64.toNat eq
      rw [offset_nat _ i (by omega), offset_nat _ j (by omega)] at h
      omega
    · intro a ha b hb eq
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
      obtain ⟨s, hs, hb⟩ := List.mem_flatMap.mp hb
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hb
      have h := congrArg UInt64.toNat eq
      have bound := bounded s (List.mem_cons_of_mem _ hs)
      have sep := pairwise.1 s hs
      rw [List.mem_range] at hi hj
      rw [offset_nat _ i (by omega), offset_nat _ j (by omega)] at h
      omega

theorem flatIndexAt_address {rs : List MemRegion} {addr : UInt64} {width before idx i : Nat}
    (found : flatIndexAt rs addr width before = some idx) (hi : i < width) :
    (byteAddresses rs)[idx - before + i]? = some (addr + i.toUInt64) := by
  induction rs generalizing before with
  | nil => contradiction
  | cons r rs ih =>
    rw [flatIndexAt] at found
    rw [byteAddresses, List.flatMap_cons]
    split at found
    · rename_i hr
      simp only [MemRegion.contains, Bool.and_eq_true, decide_eq_true_eq] at hr
      rw [← Option.some.inj found, Nat.add_sub_cancel_left,
        List.getElem?_append_left (by simp; omega),
        List.getElem?_map, List.getElem?_range (by omega), Option.map_some]
      apply congrArg some
      change r.base + UInt64.ofNat ((addr - r.base).toNat + i) = addr + UInt64.ofNat i
      rw [UInt64.ofNat_add, UInt64.ofNat_toNat, ← UInt64.add_assoc,
        UInt64.add_comm r.base, UInt64.sub_add_cancel]
    · have bound := (flatIndexAt_bound found).1
      rw [List.getElem?_append_right (by simp; omega), List.length_map, List.length_range,
        show idx - before + i - r.size = idx - (before + r.size) + i by omega]
      exact ih found

theorem flatIndex_address {layout : MemoryLayout} {addr : UInt64} {width idx i : Nat}
    (found : flatIndex layout addr width = some idx) (hi : i < width) :
    (byteAddresses layout.regions)[idx + i]? = some (addr + i.toUInt64) :=
  flatIndexAt_address found hi

theorem snapshot_getByte {layout : MemoryLayout} (mem : Memory)
    {addr : UInt64} {width idx i : Nat}
    (found : flatIndex layout addr width = some idx) (hi : i < width) :
    (expectedSnapshot layout mem)[idx + i]? = some mem[addr + i.toUInt64]? := by
  rw [expectedSnapshot_eq_map, List.getElem?_map, flatIndex_address found hi]
  rfl

/-- A single byte write changes just one snapshot cell. The address-space
    bound rules out wrapped aliases and the layout check rules out overlap. -/
theorem snapshot_setByte {layout : MemoryLayout} (mem : Memory) (byte : UInt8)
    {addr : UInt64} {width idx i : Nat} (valid : layout.valid = true)
    (found : flatIndex layout addr width = some idx) (hi : i < width) :
    expectedSnapshot layout (mem.insert (addr + i.toUInt64) byte) =
      (expectedSnapshot layout mem).set (idx + i) (some byte) := by
  obtain ⟨hk, eq⟩ := List.getElem?_eq_some_iff.mp (flatIndex_address found hi)
  rw [expectedSnapshot_eq_map, expectedSnapshot_eq_map]
  refine List.ext_getElem (by simp) ?_
  intro j hj _
  simp only [List.getElem_set, List.getElem_map, Std.HashMap.getElem?_insert,
    beq_iff_eq, ← eq, (byteAddresses_nodup valid).getElem_inj]

/-- Remaining load iterations. The word is assembled in address order,
    independently of the endian-dependent shift inside each iteration. -/
def loadLoop (mem : Memory) (addr : UInt64) (width : Nat) (endian : Endian)
    (i remaining : Nat) (acc : UInt64) : Except String UInt64 :=
  match remaining with
  | 0 => .ok acc
  | n + 1 =>
    match mem[addr + i.toUInt64]? with
    | none => .error s!"uninitialized byte at {addr + i.toUInt64}"
    | some byte => loadLoop mem addr width endian (i + 1) n
        (acc ||| (byte.toUInt64 <<< (byteShift endian width i).toUInt64))

theorem loadBytes_eq_loop (mem : Memory) (addr : UInt64) (width : Nat) (endian : Endian) :
    loadBytes mem addr width endian = loadLoop mem addr width endian 0 width 0 := by
  simp only [loadBytes, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, Nat.sub_zero,
    Nat.add_sub_cancel, Nat.div_one, bind_pure]
  suffices ∀ i n acc,
      (forIn (List.range' i n) acc fun j word =>
        match mem[addr + j.toUInt64]? with
        | some byte => pure (.yield (word ||| (byte.toUInt64 <<< (byteShift endian width j).toUInt64)))
        | _ => do
          throw s!"uninitialized byte at {addr + j.toUInt64}"
          pure (.yield word)) =
      loadLoop mem addr width endian i n acc from this 0 width 0
  intro i n
  induction n generalizing i with
  | zero => intro acc; rfl
  | succ n ih =>
    intro acc
    rw [List.range'_succ, List.forIn_cons, loadLoop]
    cases mem[addr + i.toUInt64]? with
    | none => rfl
    | some byte => exact ih _ _

private theorem loadLoop_error_ne_fuel {mem : Memory} {addr : UInt64} {width : Nat}
    {endian : Endian} {i remaining : Nat} {acc : UInt64} {msg : String}
    (h : loadLoop mem addr width endian i remaining acc = .error msg) :
    msg ≠ "instruction budget exhausted" := by
  induction remaining generalizing i acc with
  | zero => contradiction
  | succ n ih =>
    rw [loadLoop] at h
    split at h
    · cases h
      intro eq
      have := congrArg (fun s : String => s.toList.head?) eq
      simp only [toString, String.toList_append] at this
      rw [show "uninitialized byte at ".toList = 'u' :: "ninitialized byte at ".toList by decide,
        List.cons_append, List.head?_cons] at this
      exact (by decide : some 'u' ≠ "instruction budget exhausted".toList.head?) this
    · exact ih h

theorem loadBytes_error_ne_fuel {mem : Memory} {addr : UInt64} {width : Nat}
    {endian : Endian} {msg : String} (h : loadBytes mem addr width endian = .error msg) :
    msg ≠ "instruction budget exhausted" := by
  rw [loadBytes_eq_loop] at h
  exact loadLoop_error_ne_fuel h

/-- Remaining store iterations. -/
def storeLoop (mem : Memory) (addr : UInt64) (width : Nat) (endian : Endian)
    (value : UInt64) (i remaining : Nat) : Memory :=
  match remaining with
  | 0 => mem
  | n + 1 => storeLoop (mem.insert (addr + i.toUInt64) (byteAt endian width i value))
      addr width endian value (i + 1) n

theorem storeBytes_eq_loop (mem : Memory) (addr : UInt64) (width : Nat) (endian : Endian)
    (value : UInt64) :
    storeBytes mem addr width endian value = storeLoop mem addr width endian value 0 width := by
  suffices ∀ i n mem, (List.range' i n).foldl
      (fun m j => m.insert (addr + j.toUInt64) (byteAt endian width j value)) mem =
      storeLoop mem addr width endian value i n by
    rw [storeBytes, List.range_eq_range']
    exact this 0 width mem
  intro i n
  induction n generalizing i with
  | zero => intro mem; rfl
  | succ n ih =>
    intro mem
    rw [List.range'_succ, List.foldl_cons, storeLoop, ih]

end Silmaril.Proofs.Machine.BNIL.Simulation
