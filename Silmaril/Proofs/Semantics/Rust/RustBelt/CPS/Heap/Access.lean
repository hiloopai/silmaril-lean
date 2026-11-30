module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Operational.Iris.Heap.Defs

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Heap.Interpretation

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Heap

open Silmaril.Semantics.Rust.RustBelt.CPS
open Silmaril.Semantics.Rust.RustBelt.Operational (Location LockState)
open Iris Iris.Algebra Iris.BI Iris.Std Iris.Std.PartialMap Iris.ORA Auth
open scoped Iris.Algebra.TimeReceipt Silmaril.Semantics.Rust.RustBelt.CPS

private theorem of_cellResource_eq {a b : Cell} (h : cellResource 1 a = cellResource 1 b) :
    a = b := by
  obtain ⟨la, va⟩ := a
  obtain ⟨lb, vb⟩ := b
  have lock := congrArg (fun r : CellResource => r.1.2) h
  have value := Agree.toAgree_inj (congrArg Prod.snd h)
  have hv : va = vb := DiscreteO.eqv_inj value
  subst vb
  cases la <;> cases lb <;> simp_all [cellResource, lockResource]

private theorem reader_incl {cell : Cell} {q : Qp} {v : Value} {n : Nat}
    (h : some (cellResource q ⟨.rst n, v⟩) ≼ some (cellResource 1 cell)) :
    ∃ rest, cell = ⟨.rst (n + rest), v⟩ := by
  obtain ⟨lock, stored⟩ := cell
  have value := Option.some_mk_inc_total_snd h |>.2
  have hv : stored = v := (DiscreteO.eqv_inj (Agree.toAgree_included.mp value)).symm
  subst stored
  have hl := Option.some_mk_inc_right (Option.some_mk_inc_left h)
  change some (Csum.inr n : LockResource) ≼ some (lockResource lock) at hl
  rcases Csum.some_included.mp hl with invalid | writer | ⟨a, b, ha, hb, hcount⟩
  · cases lock <;> cases invalid
  · obtain ⟨_, _, bad, _, _⟩ := writer
    cases bad
  · cases ha
    cases lock with
    | wst => cases hb
    | rst m =>
      have hm : m = b := Csum.inr.inj hb
      subst m
      have ⟨rest, hrest⟩ := CommMonoidLike.included_iff.mp
        (Option.some_inc_some_iff_is_total.mp hcount)
      exact ⟨rest, by rw [hrest]⟩

variable {GF : BundledGFunctors} [G : LRustG GF]
local bi (IProp GF)

theorem heap_readers {heap : Heap} {l : Location} {q : Qp} {v : Value} (n : Nat) :
    heapCtx (GF := GF) heap ∗ mapstoState l q (.rst n) v ⊢
      ⌜∃ rest, heap l = some ⟨.rst (n + rest), v⟩⌝ := by
  unfold heapCtx heapCtxAt ownHeap mapstoState
  iintro ⟨⟨%cells, %_, %hm, -, Hheap, -⟩, Hcell⟩
  icases iOwn_cmraValid_op $$ [$Hheap $Hcell] with %hv
  obtain ⟨entry, he, hinc⟩ := Heap.singleton_inc_iff.mp (auth_both_valid_discrete.mp hv).1
  rw [hm l] at he
  cases hh : heap l with
  | none => simp [hh] at he
  | some cell =>
    simp only [hh, Option.map_some, Option.some.injEq] at he
    subst entry
    obtain ⟨rest, hcell⟩ := reader_incl hinc
    ipureintro
    exact ⟨rest, congrArg some hcell⟩

theorem heap_full_lookup {heap : Heap} {l : Location} (lock : LockState) (v : Value) :
    heapCtx (GF := GF) heap ∗ mapstoState l 1 lock v ⊢ ⌜heap l = some ⟨lock, v⟩⌝ := by
  unfold heapCtx heapCtxAt ownHeap mapstoState
  iintro ⟨⟨%cells, %_, %hm, -, Hheap, -⟩, Hcell⟩
  icases iOwn_cmraValid_op $$ [$Hheap $Hcell] with %hv
  have ⟨hi, hvalid⟩ := auth_both_valid_discrete.mp hv
  let cell := cellResource 1 ⟨lock, v⟩
  have hexcl : Exclusive cell := cellResource_full_exclusive _
  have he := (Heap.exclusive_singleton_inc_iff hexcl hvalid).mp hi
  rw [hm l] at he
  cases hh : heap l with
  | none => simp [hh] at he
  | some found =>
    simp only [hh, Option.map_some, Option.some.injEq] at he
    ipureintro
    exact congrArg some (of_cellResource_eq he)

theorem heap_reader_update {heap : Heap} {l : Location} {q : Qp} {v : Value} (n m : Nat) :
    heapCtx (GF := GF) heap ∗ mapstoState l q (.rst n) v ==∗
      ∃ rest, ⌜heap l = some ⟨.rst (n + rest), v⟩⌝ ∗
        heapCtx (heap.set l ⟨.rst (m + rest), v⟩) ∗ mapstoState l q (.rst m) v := by
  iintro ⟨Hheap, Hcell⟩
  ihave %h := heap_readers n $$ [$Hheap $Hcell]
  obtain ⟨rest, hl⟩ := h
  unfold heapCtx heapCtxAt
  icases Hheap with ⟨%cells, %blocks, %hm, %hr, Hheap, Hblocks⟩
  let cell : Cell := ⟨.rst (m + rest), v⟩
  have found : get? cells l = some (cellResource 1 ⟨.rst (n + rest), v⟩) := by
    rw [hm l, hl]; rfl
  have changeCount : (cellResource 1 ⟨.rst (n + rest), v⟩, cellResource q ⟨.rst n, v⟩)
      ~l~> (cellResource 1 cell, cellResource q ⟨.rst m, v⟩) := by
    apply LocalUpdate.prod' _ (.id _)
    apply LocalUpdate.prod' (.id _)
    apply Csum.local_update_r
    apply CommMonoidLike.leftCancelAdd_local_update
    change n + rest + m = m + rest + n
    omega
  have update := auth_update (Heap.singleton_local_update found changeCount)
  unfold ownHeap mapstoState
  imod iOwn_update_op (F := constOF (Auth CellMap)) update $$ [$Hheap $Hcell] with ⟨Hheap, Hcell⟩
  imodintro
  iexists rest
  iframe %hl Hcell
  iexists insert cells l (cellResource 1 cell), blocks
  have hlive : (heap l).isSome := by simp [hl]
  have hs := matches_set hm l cell
  have hd := freeableRel_set cell hr hlive
  iframe %hs %hd Hheap Hblocks

theorem heap_full_update {heap : Heap} {l : Location} (before after : LockState) (v w : Value) :
    heapCtx (GF := GF) heap ∗ mapstoState l 1 before v ==∗
      ⌜heap l = some ⟨before, v⟩⌝ ∗
        heapCtx (heap.set l ⟨after, w⟩) ∗ mapstoState l 1 after w := by
  iintro ⟨Hheap, Hcell⟩
  ihave %hl := heap_full_lookup before v $$ [$Hheap $Hcell]
  unfold heapCtx heapCtxAt
  icases Hheap with ⟨%cells, %blocks, %hm, %hr, Hheap, Hblocks⟩
  let old : Cell := ⟨before, v⟩
  let next : Cell := ⟨after, w⟩
  have found : get? cells l = some (cellResource 1 old) := by rw [hm l, hl]; rfl
  letI := cellResource_full_exclusive old
  have update := auth_update (Heap.singleton_local_update found
    (LocalUpdate.exclusive (y := cellResource 1 old) (cellResource_valid next)))
  unfold ownHeap mapstoState
  imod iOwn_update_op (F := constOF (Auth CellMap)) update $$ [$Hheap $Hcell] with ⟨Hheap, Hcell⟩
  imodintro
  iframe %hl Hcell
  iexists insert cells l (cellResource 1 next), blocks
  have hlive : (heap l).isSome := by simp [hl]
  have hs := matches_set hm l next
  have hd := freeableRel_set next hr hlive
  iframe %hs %hd Hheap Hblocks

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Heap
