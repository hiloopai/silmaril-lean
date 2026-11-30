module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Operational.Iris.Heap.Defs

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Heap

open Silmaril.Semantics.Rust.RustBelt.CPS
open Silmaril.Semantics.Rust.RustBelt.Operational (Location)
open Iris Iris.Algebra Iris.BI Iris.Std Iris.Std.PartialMap Iris.ORA Auth
open scoped Iris.Algebra.TimeReceipt Silmaril.Semantics.Rust.RustBelt.CPS

private def encode (heap : Heap) : List Location → CellMap
  | [] => ∅
  | l :: ls =>
    match heap l with
    | none => encode heap ls
    | some cell => insert (encode heap ls) l (cellResource 1 cell)

private theorem encode_get (heap : Heap) (ls : List Location) (l : Location) :
    get? (encode heap ls) l =
      if l ∈ ls then (heap l).map (cellResource 1) else none := by
  induction ls with
  | nil => simp [encode, get?_empty]
  | cons k ks ih =>
    by_cases h : k = l
    · subst k
      cases hl : heap l with
      | none => simp [encode, hl, ih]
      | some cell => simp [encode, hl, get?_insert_eq rfl]
    · cases hl : heap k <;> simp [encode, hl, ih, get?_insert_ne h, Ne.symm h]

theorem cellResource_valid (cell : Cell) : ✓ cellResource 1 cell :=
  ⟨⟨Rat.le_refl, by
    obtain ⟨lock, _⟩ := cell
    cases lock <;> trivial⟩, Agree.toAgree_valid⟩

theorem cellResource_full_exclusive (cell : Cell) : Exclusive (cellResource 1 cell) := by
  unfold cellResource
  infer_instance

private theorem matches_valid {heap : Heap} {cells : CellMap} (matchHeap : HeapMatches heap cells) :
    ✓ cells := by
  intro key
  change ✓ get? cells key
  rw [matchHeap]
  cases heap key with
  | none => trivial
  | some cell => exact cellResource_valid cell

theorem heapMatches_finite {heap : Heap} {cells : CellMap} (matchHeap : HeapMatches heap cells) :
    heap.Finite := by
  refine ⟨(FiniteMap.toList cells).map Prod.fst, ?_⟩
  intro l hl
  cases h : heap l with
  | none => simp [h] at hl
  | some cell =>
    have entry := toList_get.mpr ((matchHeap l).trans (by rw [h]; rfl))
    exact List.mem_map.mpr ⟨(l, cellResource 1 cell), entry, rfl⟩

theorem matches_set {heap : Heap} {cells : CellMap} (matchHeap : HeapMatches heap cells)
    (l : Location) (c : Cell) :
    HeapMatches (heap.set l c) (insert cells l (cellResource 1 c)) := by
  intro k
  by_cases h : k = l
  · subst k
    simp [Heap.set, get?_insert_eq rfl]
  · rw [get?_insert_ne (Ne.symm h), matchHeap]
    simp [Heap.set, h]

theorem freeableRel_set {heap : Heap} {blocks : BlockMap} {l : Location} (c : Cell)
    (rel : FreeableRel heap blocks) (hl : (heap l).isSome) : FreeableRel (heap.set l c) blocks := by
  intro b entry hb
  obtain ⟨hne, hdom⟩ := rel b entry hb
  refine ⟨hne, fun i => ?_⟩
  rw [← hdom]
  by_cases h : (⟨b, i⟩ : Location) = l <;> simp [Heap.set, h, hl]

variable {GF : BundledGFunctors}
local bi (IProp GF)

theorem heap_init [LRustPreG GF] {heap : Heap} (finite : heap.Finite) :
    ⊢ |==> ∃ γ, heapCtxAt (GF := GF) γ heap := by
  obtain ⟨support, hs⟩ := finite
  have matchHeap : HeapMatches heap (encode heap support) := by
    intro l
    rw [encode_get]
    cases h : heap l with
    | none => simp
    | some cell => simp [hs l (by simp [h])]
  imod iOwn_alloc (F := constOF (Auth CellMap)) (● encode heap support)
    (auth_valid.mpr (matches_valid matchHeap)) with ⟨%γh, Hh⟩
  imod iOwn_alloc (F := constOF (Auth BlockMap)) (● (∅ : BlockMap))
    (auth_valid.mpr Heap.valid_empty) with ⟨%γb, Hb⟩
  imodintro
  iexists (⟨γh, γb⟩ : HeapNames)
  unfold heapCtxAt
  iexists encode heap support, (∅ : BlockMap)
  iframe %matchHeap
  isplitr [Hh Hb]
  · ipureintro
    intro b entry h
    rw [get?_empty] at h
    contradiction
  · unfold ownHeap ownBlocks
    iframe

theorem heapCtx_finite [LRustG GF] (heap : Heap) : heapCtx (GF := GF) heap ⊢ ⌜heap.Finite⌝ := by
  unfold heapCtx heapCtxAt
  iintro ⟨%cells, %_, %hm, -, -, -⟩
  ipureintro
  exact heapMatches_finite hm

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Heap
