module

public import Silmaril.Languages.Starlark.Lists.Freeze.Defs

public section

namespace Silmaril.Proofs.Languages.Starlark.Lists

open Silmaril.Languages.Starlark.Lists

variable {mode : FreezeMode}

private theorem canMark_iff {heap : Heap} {roots marked : List Address} {a : Address} :
    heap.canMark roots marked a mode = true ↔
      a ∈ roots ∨ ∃ parent ∈ marked, a ∈ heap.children parent mode := by
  simp [Heap.canMark, List.any_eq_true]

private theorem mark_sound (heap : Heap) (roots remaining marked : List Address)
    (live : ∀ a ∈ remaining, a < heap.size)
    (seen : ∀ a ∈ marked, ReachesBy heap roots mode a) :
    ∀ a ∈ heap.mark roots remaining marked mode, ReachesBy heap roots mode a := by
  rw [Heap.mark]
  split
  · exact seen
  next address found =>
    have mem := List.mem_of_find?_eq_some found
    have can : heap.canMark roots marked address mode = true :=
      List.find?_some (p := fun a => heap.canMark roots marked a mode) found
    have eligible := canMark_iff.mp can
    have reached : ReachesBy heap roots mode address := by
      rcases eligible with root | ⟨parent, visited, child⟩
      · exact .root (live address mem) root
      · exact .child (live address mem) (seen parent visited) child
    apply mark_sound heap roots (remaining.erase address) (address :: marked)
    · exact fun a h => live a (List.mem_of_mem_erase h)
    · intro a h
      rcases List.mem_cons.mp h with rfl | h
      · exact reached
      · exact seen a h
termination_by remaining.length
decreasing_by
  simp only [List.length_erase_of_mem mem]
  have positive := List.length_pos_of_mem mem
  omega

private theorem mark_closed (heap : Heap) (roots remaining marked : List Address)
    (cover : ∀ a, a < heap.size → a ∈ remaining ∨ a ∈ marked) :
    let result := heap.mark roots remaining marked mode
    (∀ a ∈ marked, a ∈ result) ∧
      (∀ a, a < heap.size → heap.canMark roots result a mode = true → a ∈ result) := by
  dsimp
  rw [Heap.mark]
  split
  next exhausted =>
    refine ⟨fun _ h => h, ?_⟩
    intro a live eligible
    rcases cover a live with remaining | visited
    · exact False.elim (List.find?_eq_none.mp exhausted a remaining eligible)
    · exact visited
  next address found =>
    have mem := List.mem_of_find?_eq_some found
    have cover' : ∀ a, a < heap.size → a ∈ remaining.erase address ∨ a ∈ address :: marked := by
      intro a live
      by_cases same : a = address
      · exact Or.inr (List.mem_cons.mpr (Or.inl same))
      · rcases cover a live with todo | seen
        · exact Or.inl ((List.mem_erase_of_ne same).mpr todo)
        · exact Or.inr (List.mem_cons_of_mem address seen)
    obtain ⟨preserved, closed⟩ := mark_closed heap roots (remaining.erase address)
      (address :: marked) cover'
    exact ⟨fun a h => preserved a (List.mem_cons_of_mem address h), closed⟩
termination_by remaining.length
decreasing_by
  simp only [List.length_erase_of_mem mem]
  have positive := List.length_pos_of_mem mem
  omega

theorem mark_iff (heap : Heap) (roots : List Address) (a : Address) :
    a ∈ heap.mark roots (List.range heap.size) [] mode ↔ ReachesBy heap roots mode a := by
  constructor
  · exact mark_sound heap roots _ _ (fun _ h => List.mem_range.mp h) (by simp)
      a
  · have closed := (mark_closed (mode := mode) heap roots (List.range heap.size) []
      (fun _ live => Or.inl (List.mem_range.mpr live))).2
    intro reaches
    induction reaches with
    | root live root => exact closed _ live (canMark_iff.mpr (Or.inl root))
    | child live _ edge ih => exact closed _ live (canMark_iff.mpr (Or.inr ⟨_, ih, edge⟩))

theorem freezes_freeze (heap : Heap) (roots : List Address) :
    Freezes heap roots (heap.freeze roots mode) mode := by
  constructor
  · simp [Heap.freeze]
  · intro a before found
    refine ⟨before.frozen || (heap.mark roots (List.range heap.size) [] mode).contains a, ?_, ?_⟩
    · simp [Heap.freeze, found]
    · simp [mark_iff]

theorem eq_freeze_of_freezes {heap after : Heap} {roots : List Address}
    (h : Freezes heap roots after mode) : heap.freeze roots mode = after := by
  apply Array.ext_getElem?
  intro a
  cases found : heap[a]? with
  | none =>
    rw [Array.getElem?_eq_none_iff] at found
    have absent : after[a]? = none := Array.getElem?_eq_none_iff.mpr (h.size_eq ▸ found)
    simp [Heap.freeze, Array.getElem?_eq_none_iff.mpr found, absent]
  | some before =>
    obtain ⟨expected, heapHit, expectedIff⟩ := (freezes_freeze (mode := mode) heap roots).cell a before found
    obtain ⟨actual, afterHit, actualIff⟩ := h.cell a before found
    have eq : expected = actual := Bool.eq_iff_iff.mpr (expectedIff.trans actualIff.symm)
    rw [heapHit, afterHit, eq]

theorem keyOf_freeze (state : State) (roots : List Value) (value : Value) :
    (state.freeze roots mode).keyOf value = state.keyOf value := by
  cases value with
  | scalar | list | dict | set | function | moduleObj | string | rawString | bytes | stringElems | stringElemOrds | stringCodepoints | bytesElems | range => rfl
  | builtin id => cases id <;> rfl
  | tuple address =>
    let rootAddresses := roots.filterMap Value.address?
    have h := freezes_freeze (mode := mode) state.heap rootAddresses
    cases found : state.heap[address]? with
    | none =>
      have stillAbsent : (state.heap.freeze rootAddresses mode)[address]? = none :=
        Array.getElem?_eq_none_iff.mpr (h.size_eq ▸ Array.getElem?_eq_none_iff.mp found)
      change State.keyOf { state with heap := state.heap.freeze rootAddresses mode } (.tuple address) = _
      simp [State.keyOf, found, stillAbsent]
    | some old =>
      obtain ⟨flag, stillPresent, _⟩ := h.cell address old found
      change State.keyOf { state with heap := state.heap.freeze rootAddresses mode } (.tuple address) = _
      cases old with
      | mk contents frozen =>
        cases contents with
        | list elements => simp [State.keyOf, found, stillPresent]
        | tuple elements code => cases code <;> simp [State.keyOf, found, stillPresent]
        | dict entries => simp [State.keyOf, found, stillPresent]
        | set | binding | function | boundSearch | moduleObj | hostObject => simp [State.keyOf, found, stillPresent]

theorem editCell_frozen (state : State) (address : Address)
    (edit : Contents → Except Error Contents) {cell : Cell}
    (found : state.heap[address]? = some cell) (frozen : cell.frozen = true) :
    editCell address edit state = .error (.frozen address) state := by
  simp [editCell, getCell, bind, EStateM.bind, found, frozen]

end Silmaril.Proofs.Languages.Starlark.Lists
