module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Operational.Iris.Heap.Defs

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Heap.Allocation
import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Heap.Interpretation

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Heap

open Silmaril.Semantics.Rust.RustBelt.CPS
open Silmaril.Semantics.Rust.RustBelt.Operational (Location InRange)
open Iris Iris.Algebra Iris.BI Iris.Std Iris.Std.PartialMap Iris.ORA Auth
open scoped Iris.Algebra.TimeReceipt Silmaril.Semantics.Rust.RustBelt.CPS

private theorem free_range {heap : Heap} {blocks : BlockMap} {l : Location} {n : Nat}
    (rel : FreeableRel heap blocks) (entry : get? blocks l.block = some (1, blockOffsets l.offset n)) :
    0 < n ∧ ∀ i, (heap (l.shift i)).isSome ↔ 0 ≤ i ∧ i < (n : Int) := by
  obtain ⟨hne, hdom⟩ := rel _ _ entry
  constructor
  · cases n with
    | zero => exact (hne rfl).elim
    | succ n => omega
  · intro i
    change (heap ⟨l.block, l.offset + i⟩).isSome ↔ _
    rw [hdom]
    change (get? (blockOffsets l.offset n) (l.offset + i)).isSome ↔ _
    rw [offset_lookup]
    split <;> simp <;> omega

private theorem freeableRel_freeMem {heap : Heap} {blocks : BlockMap} (l : Location) (n : Nat)
    (rel : FreeableRel heap blocks) :
    FreeableRel (heap.freeMem l n) (delete blocks l.block) := by
  intro b entry he
  by_cases hb : l.block = b
  · rw [get?_delete_eq hb] at he
    contradiction
  · rw [get?_delete_ne hb] at he
    obtain ⟨hne, hdom⟩ := rel _ _ he
    exact ⟨hne, fun i => by simpa [Heap.freeMem, InRange, Ne.symm hb] using hdom i⟩

private theorem matches_delete {heap : Heap} {l : Location} {n : Nat} {cells : CellMap}
    (hm : HeapMatches (heap.freeMem (l.shift 1) n) cells) :
    HeapMatches (heap.freeMem l (n + 1 : Nat)) (delete cells l) := by
  intro k
  by_cases h : k = l
  · subst k
    have hr : InRange l ((n : Int) + 1) l := by simp [InRange]
    simp [get?_delete_eq rfl, Heap.freeMem, hr]
  · rw [get?_delete_ne (Ne.symm h), hm]
    simp only [Heap.freeMem, range_succ_of_ne l k n h]

variable {GF : BundledGFunctors} [G : LRustG GF]
local bi (IProp GF)

private theorem free_cells (heap : Heap) (l : Location) (vs : List Value) (cells : CellMap)
    (hm : HeapMatches heap cells) :
    ownHeap (GF := GF) G.names cells ∗ mapstoVec l 1 vs ==∗
      ∃ next, ⌜HeapMatches (heap.freeMem l vs.length) next⌝ ∗ ownHeap G.names next := by
  induction vs generalizing l with
  | nil =>
    have hz : heap.freeMem l 0 = heap := by
      funext k
      have hn : ¬ InRange l 0 k := by simp [InRange]
      simp [Heap.freeMem, hn]
    simp only [List.length_nil, Int.ofNat_zero, hz, mapstoVec]
    iintro ⟨H, -⟩
    imodintro
    iexists cells
    iframe %hm H
  | cons v vs ih =>
    simp only [mapstoVec, List.length_cons]
    iintro ⟨H, Hcell, Hvec⟩
    imod ih (l.shift 1) $$ [$H $Hvec] with ⟨%tail, %ht, H⟩
    let cell := cellResource 1 ⟨.rst 0, v⟩
    letI : Exclusive cell := cellResource_full_exclusive _
    have update := auth_update_dealloc (Heap.delete_singleton_local_update (m := tail) (i := l) cell)
    unfold ownHeap mapsto mapstoState
    imod iOwn_update_op (F := constOF (Auth CellMap)) update $$ [$H $Hcell] with H
    imodintro
    iexists delete tail l
    have hnext := matches_delete ht
    iframe %hnext H

theorem heap_free {heap : Heap} {l : Location} (vs : List Value) :
    heapCtx (GF := GF) heap ∗ mapstoVec l 1 vs ∗ freeable l 1 vs.length ==∗
      ⌜0 < vs.length⌝ ∗
      ⌜∀ i, (heap (l.shift i)).isSome ↔ 0 ≤ i ∧ i < (vs.length : Int)⌝ ∗
      heapCtx (heap.freeMem l vs.length) := by
  unfold heapCtx heapCtxAt
  iintro ⟨⟨%cells, %blocks, %hm, %hr, Hcells, Hblocks⟩, Hvec, Hfree⟩
  unfold ownBlocks freeable
  let entry : Qp × OffsetMap := (1, blockOffsets l.offset vs.length)
  icases iOwn_cmraValid_op $$ [$Hblocks $Hfree] with %hv
  have ⟨hinc, hvalid⟩ := auth_both_valid_discrete.mp hv
  letI : Exclusive entry := by dsimp [entry]; infer_instance
  have hb := (Heap.exclusive_singleton_inc_iff (x := entry) inferInstance hvalid).mp hinc
  obtain ⟨hpos, hrange⟩ := free_range hr hb
  imod free_cells heap l vs cells hm $$ [$Hcells $Hvec] with ⟨%next, %hnext, Hcells⟩
  have update := auth_update_dealloc
    (Heap.delete_singleton_local_update (m := blocks) (i := l.block) entry)
  imod iOwn_update_op (F := constOF (Auth BlockMap)) update $$ [$Hblocks $Hfree] with Hblocks
  imodintro
  iframe %hpos %hrange
  iexists next, delete blocks l.block
  have hrel := freeableRel_freeMem l vs.length hr
  iframe %hrel %hnext Hcells Hblocks

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Heap
