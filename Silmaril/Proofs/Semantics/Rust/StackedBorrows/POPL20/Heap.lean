module

public import Silmaril.Semantics.Rust.StackedBorrows.POPL20.Memory.Defs
import Silmaril.Proofs.Semantics.Rust.StackedBorrows.POPL20.Memory

public section

namespace Silmaril.Proofs.Semantics.Rust.StackedBorrows.POPL20

open Silmaril.Semantics.Rust.StackedBorrows.POPL20
open Std.ExtHashMap

private theorem range_getElem? {base : Location} {i size : Nat} (hi : i < size) :
    (base.range size)[i]? = some (base.shift i) := by
  simp [Location.range, List.getElem?_range hi]

private theorem read_cons {heap : Heap} {loc : Location} {locs : List Location} {value : Value} :
    ((loc :: locs).mapM fun key => heap[key]?) = some value ↔
      ∃ scalar rest, heap[loc]? = some scalar ∧
        (locs.mapM fun key => heap[key]?) = some rest ∧ value = scalar :: rest := by
  simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq]
  constructor
  · rintro ⟨scalar, lookup, rest, tail, rfl⟩
    exact ⟨scalar, rest, lookup, tail, rfl⟩
  · rintro ⟨scalar, rest, lookup, tail, rfl⟩
    exact ⟨scalar, lookup, rest, tail, rfl⟩

private theorem read_locations_iff {heap : Heap} {locs : List Location} {value : Value} :
    (locs.mapM fun loc => heap[loc]?) = some value ↔
      value.length = locs.length ∧
        ∀ i : Nat, i < locs.length → (locs[i]?.bind fun loc => heap[loc]?) = value[i]? := by
  induction locs generalizing value with
  | nil => simp [Option.pure_def]
  | cons loc locs ih =>
    cases value with
    | nil =>
      rw [read_cons]
      simp
    | cons scalar rest =>
      rw [read_cons]
      constructor
      · rintro ⟨head, tail, lookup, readTail, same⟩
        obtain ⟨rfl, rfl⟩ := List.cons.inj same
        obtain ⟨length, agree⟩ := ih.mp readTail
        refine ⟨congrArg Nat.succ length, ?_⟩
        intro i hi
        cases i with
        | zero => exact lookup
        | succ i => exact agree i (Nat.lt_of_succ_lt_succ hi)
      · rintro ⟨length, all⟩
        exact ⟨scalar, rest, all 0 (Nat.zero_lt_succ _),
          ih.mpr ⟨Nat.succ.inj length, fun i hi => all (i + 1) (Nat.succ_lt_succ hi)⟩,
          rfl⟩

theorem readMem_eq_some_iff {heap base size value} :
    readMem heap base size = some value ↔
      value.length = size ∧ ∀ i : Nat, i < size → heap[base.shift i]? = value[i]? := by
  have length : (base.range size).length = size := by simp [Location.range]
  rw [readMem, read_locations_iff, length]
  simp +contextual [range_getElem?, Option.bind]

theorem heapRangeDefined_iff {heap base size} :
    heapRangeDefined heap base size = true ↔
      ∀ i : Nat, i < size → (heap[base.shift i]?).isSome := by
  rw [heapRangeDefined, List.all_eq_true]
  constructor
  · intro valid i hi
    exact valid _ (mem_range.mpr ⟨i, hi, rfl⟩)
  · intro valid loc covered
    obtain ⟨i, hi, rfl⟩ := mem_range.mp covered
    exact valid i hi

private theorem filter_true {value : Option Scalar} :
    value.filter (fun _ => true) = value := by cases value <;> rfl

private theorem heap_no_extra_locations {heap : Heap} {base : Location} {size : Nat} :
    (heap.filter fun loc _ => decide (loc.block = base.block) && !(base.inRange size loc)).isEmpty =
        true ↔
      ∀ loc : Location, loc.block = base.block → loc ∉ base.range size → heap[loc]? = none := by
  rw [isEmpty_iff]
  constructor
  · intro empty loc same outside
    have lookup := congrArg (fun (h : Heap) => h[loc]?) empty
    have miss : base.inRange size loc = false := Bool.eq_false_iff.mpr
      (fun h => outside (inRange_iff.mp h))
    simpa only [getElem?_filter', getElem?_empty, same, miss, decide_true, Bool.not_false,
      Bool.and_true, filter_true] using lookup
  · intro absent
    apply ext_getElem?
    intro loc
    rw [getElem?_filter', getElem?_empty]
    by_cases same : loc.block = base.block
    · by_cases inside : loc ∈ base.range size
      · simp [inRange_iff.mpr inside]
      · simp [absent loc same inside]
    · simp [same]

theorem heapBlockExact_iff {heap base size} :
    heapBlockExact heap base size = true ↔
      ∀ loc : Location, loc.block = base.block →
        ((heap[loc]?).isSome ↔ loc ∈ base.range size) := by
  rw [heapBlockExact, Bool.and_eq_true, heapRangeDefined_iff, heap_no_extra_locations]
  constructor
  · rintro ⟨defined, absent⟩ loc same
    constructor
    · intro present
      by_cases covered : loc ∈ base.range size
      · exact covered
      · simp [absent loc same covered] at present
    · intro covered
      obtain ⟨i, hi, rfl⟩ := mem_range.mp covered
      exact defined i hi
  · intro exactBlock
    refine ⟨fun i hi => (exactBlock (base.shift i) rfl).mpr (mem_range.mpr ⟨i, hi, rfl⟩), ?_⟩
    intro loc same outside
    by_cases gone : heap[loc]? = none
    · exact gone
    · exact (outside ((exactBlock loc same).mp (Option.isSome_iff_ne_none.mpr gone))).elim

theorem writeMem_inside {heap base value} {i : Nat} (hi : i < value.length) :
    (writeMem heap base value)[base.shift i]? = value[i]? := by
  let locations := base.range value.length
  have keys : (locations.zip value).map Prod.fst = locations :=
    List.map_fst_zip (by simp [locations, Location.range])
  have distinct := range_nodup base value.length
  change locations.Nodup at distinct
  rw [← keys, List.Nodup, List.pairwise_map] at distinct
  have listed : (base.shift i, value[i]) ∈ locations.zip value :=
    List.mem_iff_getElem?.mpr ⟨i, List.getElem?_zip_eq_some.mpr
      ⟨range_getElem? hi, List.getElem?_eq_getElem hi⟩⟩
  rw [List.getElem?_eq_getElem hi]
  exact getElem?_insertMany_list_of_mem (beq_self_eq_true _)
    (distinct.imp (fun different => beq_eq_false_iff_ne.mpr different)) listed

theorem writeMem_outside {heap base value loc} (outside : loc ∉ base.range value.length) :
    (writeMem heap base value)[loc]? = heap[loc]? := by
  apply getElem?_insertMany_list_of_contains_eq_false
  rw [List.map_fst_zip (by simp [Location.range])]
  simpa using outside

theorem freeMem_lookup {heap base size loc} :
    (freeMem heap base size)[loc]? =
      if loc ∈ base.range size then none else heap[loc]? := by
  rw [freeMem, getElem?_filter']
  by_cases inside : loc ∈ base.range size
  · simp [inside, inRange_iff.mpr inside]
  · have outside : base.inRange size loc = false :=
      Bool.eq_false_iff.mpr (fun h => inside (inRange_iff.mp h))
    simp [inside, outside, filter_true]

theorem copyRange_eq_some_iff {memory base size tag calls value after} :
    copyRange memory base size tag calls = some (value, after) ↔
      readMem memory.heap base size = some value ∧
        memoryAccess memory.stacks base size .read tag calls = some after.stacks ∧
        after.heap = memory.heap := by
  cases after
  cases read : readMem memory.heap base size <;>
    cases access : memoryAccess memory.stacks base size .read tag calls <;>
    simp [copyRange, read, access, and_comm, eq_comm (a := memory.heap)]

theorem writeRange_eq_some_iff {memory base size tag calls value after} :
    writeRange memory base size tag calls value = some after ↔
      value.length = size ∧ heapRangeDefined memory.heap base size = true ∧
        memoryAccess memory.stacks base size .write tag calls = some after.stacks ∧
        after.heap = writeMem memory.heap base value := by
  cases after
  by_cases length : value.length = size <;>
    cases defined : heapRangeDefined memory.heap base size <;>
    cases access : memoryAccess memory.stacks base size .write tag calls <;>
    simp [writeRange, length, defined, access, and_comm, eq_comm (a := writeMem _ _ _)]

theorem freeRange_eq_some_iff {memory base size tag calls after} :
    freeRange memory base size tag calls = some after ↔
      heapBlockExact memory.heap base size = true ∧
        memoryDeallocated memory.stacks base size tag calls = some after.stacks ∧
        after.heap = freeMem memory.heap base size := by
  cases after
  cases exactBlock : heapBlockExact memory.heap base size <;>
    cases access : memoryDeallocated memory.stacks base size tag calls <;>
    simp [freeRange, exactBlock, access, and_comm, eq_comm (a := freeMem _ _ _)]

end Silmaril.Proofs.Semantics.Rust.StackedBorrows.POPL20
