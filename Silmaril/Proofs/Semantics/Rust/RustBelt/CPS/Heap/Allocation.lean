module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Operational.Iris.Heap.Defs

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Heap.Interpretation

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Heap

open Silmaril.Semantics.Rust.RustBelt.CPS
open Silmaril.Semantics.Rust.RustBelt.Operational (Location InRange)
open Iris Iris.Algebra Iris.BI Iris.Std Iris.Std.PartialMap Iris.ORA Auth
open scoped Iris.Algebra.TimeReceipt Silmaril.Semantics.Rust.RustBelt.CPS

theorem offset_lookup (start i : Int) (n : Nat) :
    get? (blockOffsets start n) i =
      if start ≤ i ∧ i < start + (n : Int) then some (.excl ()) else none := by
  induction n generalizing start with
  | zero =>
    have h : ¬ (start ≤ i ∧ i < start + (0 : Nat)) := by omega
    simp only [blockOffsets, get?_empty, ite_eq_right h]
  | succ n ih =>
    rw [blockOffsets]
    by_cases h : start = i
    · rw [get?_insert_eq h, ite_eq_left (by omega)]
    · rw [get?_insert_ne h, ih]
      have bounds : (start + 1 ≤ i ∧ i < start + 1 + (n : Int)) ↔
          (start ≤ i ∧ i < start + (n + 1 : Nat)) := by omega
      simp only [bounds]

private theorem offsets_valid (start : Int) (n : Nat) : ✓ blockOffsets start n := by
  induction n generalizing start with
  | zero => exact Heap.valid_empty
  | succ n ih => exact Heap.insert_valid trivial (ih (start + 1))

private theorem fresh_block {heap : Heap} {blocks : BlockMap} {l : Location}
    (rel : FreeableRel heap blocks) (fresh : ∀ i, heap (l.shift i) = none) :
    get? blocks l.block = none := by
  cases h : get? blocks l.block with
  | none => rfl
  | some entry =>
    obtain ⟨hne, hdom⟩ := rel _ _ h
    exfalso
    apply hne
    apply equiv_iff_eq.mp
    intro i
    have he := fresh (i - l.offset)
    have hl : l.shift (i - l.offset) = ⟨l.block, i⟩ := by
      simp [Location.shift]; omega
    rw [hl] at he
    simpa [he, get?_empty, Option.isSome_iff_ne_none] using (hdom i).symm

private theorem freeableRel_initMem {heap : Heap} {blocks : BlockMap} {l : Location} {n : Nat}
    (positive : 0 < n) (rel : FreeableRel heap blocks) (fresh : ∀ i, heap (l.shift i) = none) :
    FreeableRel (heap.initMem l n) (insert blocks l.block (1, blockOffsets l.offset n)) := by
  intro b entry hb
  by_cases h : l.block = b
  · subst b
    rw [get?_insert_eq rfl] at hb
    obtain rfl := Option.some.inj hb
    constructor
    · intro he
      change blockOffsets l.offset n = ∅ at he
      have lookup := offset_lookup l.offset l.offset n
      rw [he, get?_empty, ite_eq_left (by omega)] at lookup
      contradiction
    · intro i
      have hs : l.shift (i - l.offset) = ⟨l.block, i⟩ := by
        simp [Location.shift]; omega
      have hn := hs ▸ fresh (i - l.offset)
      rw [offset_lookup]
      have hr : InRange l n ⟨l.block, i⟩ ↔ l.offset ≤ i ∧ i < l.offset + (n : Int) := by
        simp only [InRange, _root_.true_and]
        omega
      simp only [Heap.initMem]
      simp only [hr]
      split <;> simp_all
  · rw [get?_insert_ne h] at hb
    obtain ⟨hne, hdom⟩ := rel b entry hb
    exact ⟨hne, fun i => by simpa [Heap.initMem, InRange, Ne.symm h] using hdom i⟩

private theorem initMem_zero (heap : Heap) (l : Location) : heap.initMem l 0 = heap := by
  funext k
  have hn : ¬ InRange l 0 k := by simp [InRange]
  simp [Heap.initMem, hn]

theorem range_succ_of_ne (l k : Location) (n : Nat) (h : k ≠ l) :
    InRange l (n + 1 : Nat) k ↔ InRange (l.shift 1) n k := by
  obtain ⟨kb, ki⟩ := k
  obtain ⟨lb, li⟩ := l
  simp only [InRange, Location.shift] at *
  by_cases he : kb = lb
  · subst kb
    simp only [_root_.true_and]
    have hn : ki ≠ li := fun he => h (by rw [he])
    omega
  · simp [he]

private theorem initMem_succ (heap : Heap) (l : Location) (n : Nat) :
    heap.initMem l (n + 1 : Nat) =
      (heap.initMem (l.shift 1) n).set l ⟨.rst 0, .lit .poison⟩ := by
  funext k
  by_cases h : k = l
  · subst k
    have hr : InRange l ((n : Int) + 1) l := by simp [InRange]
    simp [Heap.initMem, Heap.set, hr]
  · simp only [Heap.set, ite_eq_right h, Heap.initMem, range_succ_of_ne l k n h]

variable {GF : BundledGFunctors} [G : LRustG GF]
local bi (IProp GF)

private theorem alloc_cells (heap : Heap) (l : Location) (n : Nat) (cells : CellMap)
    (hmatches : HeapMatches heap cells) (fresh : ∀ i, heap (l.shift i) = none) :
    ownHeap (GF := GF) G.names cells ==∗
      ∃ next, ⌜HeapMatches (heap.initMem l n) next⌝ ∗ ownHeap G.names next ∗
        mapstoVec l 1 (List.replicate n (.lit .poison)) := by
  induction n generalizing l with
  | zero =>
    rw [show heap.initMem l (0 : Nat) = heap from initMem_zero heap l]
    simp only [List.replicate_zero, mapstoVec]
    iintro H
    imodintro
    iexists cells
    iframe %hmatches H
  | succ n ih =>
    have htail : ∀ i, heap ((l.shift 1).shift i) = none := by
      intro i
      have hs : (l.shift 1).shift i = l.shift (1 + i) := by simp [Location.shift, Int.add_assoc]
      rw [hs]
      exact fresh _
    iintro H
    imod ih (l.shift 1) htail $$ H with ⟨%tail, %htail, H, Hvec⟩
    let poison : Cell := ⟨.rst 0, .lit .poison⟩
    have hl : (heap.initMem (l.shift 1) n) l = none := by
      have hr : ¬ InRange (l.shift 1) n l := by simp [InRange, Location.shift]; omega
      have hs : l.shift 0 = l := by cases l; simp [Location.shift]
      rw [Heap.initMem, ite_eq_right hr, ← hs]
      exact fresh 0
    have freshCell : get? tail l = none := by rw [htail l, hl]; rfl
    have update := auth_update_alloc
      (Heap.alloc_singleton_local_update freshCell (cellResource_valid poison))
    rw [initMem_succ, List.replicate_succ, mapstoVec]
    unfold ownHeap mapsto mapstoState
    imod iOwn_update (F := constOF (Auth CellMap)) update $$ H with ⟨H, Hcell⟩
    imodintro
    iexists insert tail l (cellResource 1 poison)
    have hm := matches_set htail l poison
    iframe %hm H Hcell Hvec

theorem heap_alloc {heap : Heap} {l : Location} {n : Nat}
    (positive : 0 < n) (fresh : ∀ i, heap (l.shift i) = none) :
    heapCtx (GF := GF) heap ==∗ heapCtx (heap.initMem l n) ∗
      freeable l 1 n ∗ mapstoVec l 1 (List.replicate n (.lit .poison)) := by
  unfold heapCtx heapCtxAt
  iintro ⟨%cells, %blocks, %hmatches, %rel, Hcells, Hblocks⟩
  imod alloc_cells heap l n cells hmatches fresh $$ Hcells with ⟨%next, %hm, Hcells, Hvec⟩
  let entry : Qp × OffsetMap := (1, blockOffsets l.offset n)
  have hv : ✓ entry := ⟨Rat.le_refl, offsets_valid l.offset n⟩
  have update := auth_update_alloc (Heap.alloc_singleton_local_update (fresh_block rel fresh) hv)
  unfold ownBlocks freeable
  imod iOwn_update (F := constOF (Auth BlockMap)) update $$ Hblocks with ⟨Hblocks, Hfree⟩
  imodintro
  iframe Hfree Hvec
  iexists next, insert blocks l.block entry
  have hr := freeableRel_initMem positive rel fresh
  iframe %hm %hr Hcells Hblocks

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Heap
