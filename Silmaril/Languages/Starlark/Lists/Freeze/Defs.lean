module

public import Silmaril.Languages.Starlark.Lists.Defs

@[expose] public section

namespace Silmaril.Languages.Starlark.Lists

inductive FreezeMode where
  | publication | explicit
  deriving Repr, DecidableEq

/-- Go list, dictionary, set and hasfields `Freeze` methods return immediately when
already frozen. Tuples, functions, and capture cells still visit their fields. -/
def Cell.freezeBarrier (cell : Cell) : Bool :=
  cell.frozen && match cell.contents with
    | .list _ | .dict _ | .set _ | .hostObject .hasFields _ => true
    | _ => false

def Heap.children (heap : Heap) (address : Address) (mode : FreezeMode := .publication) : List Address :=
  match heap[address]? with
  | some cell => if mode == .explicit && cell.freezeBarrier then [] else cell.contents.children
  | none => []

/-- Reachability among live cells, with edges determined on the entry heap. -/
inductive ReachesBy (heap : Heap) (roots : List Address) (mode : FreezeMode) : Address → Prop where
  | root {a : Address} : a < heap.size → a ∈ roots → ReachesBy heap roots mode a
  | child {a b : Address} : b < heap.size → ReachesBy heap roots mode a →
      b ∈ heap.children a mode → ReachesBy heap roots mode b

abbrev Reaches (heap : Heap) (roots : List Address) := ReachesBy heap roots .publication

/-- A frozen heap preserves the addresses and elements and freezes exactly
the previously frozen cells and the live cells reachable from the roots. -/
structure Freezes (heap : Heap) (roots : List Address) (after : Heap)
    (mode : FreezeMode := .publication) : Prop where
  size_eq : after.size = heap.size
  cell (a : Address) (before : Cell) (found : heap[a]? = some before) :
    ∃ frozen : Bool, after[a]? = some { before with frozen } ∧
      (frozen = true ↔ before.frozen = true ∨ ReachesBy heap roots mode a)

def Heap.canMark (heap : Heap) (roots marked : List Address) (a : Address)
    (mode : FreezeMode := .publication) : Bool :=
  roots.contains a || marked.any (fun parent => (heap.children parent mode).contains a)

/-- Saturate the marked set by selecting one eligible, unmarked address at a time.
Remove it from `remaining` before following any of its outgoing edges. -/
def Heap.mark (heap : Heap) (roots remaining marked : List Address)
    (mode : FreezeMode := .publication) : List Address :=
  match _found : remaining.find? (fun a => heap.canMark roots marked a mode) with
  | none => marked
  | some address => heap.mark roots (remaining.erase address) (address :: marked) mode
termination_by remaining.length
decreasing_by
  have mem := List.mem_of_find?_eq_some _found
  simp only [List.length_erase_of_mem mem]
  have positive := List.length_pos_of_mem mem
  omega

def Heap.freeze (heap : Heap) (roots : List Address) (mode : FreezeMode := .publication) : Heap :=
  let marked := heap.mark roots (List.range heap.size) [] mode
  heap.mapIdx fun address cell => { cell with frozen := cell.frozen || marked.contains address }

/-- Preserve the logical heap's size, addresses and contents; only frozen
bits can change. Scalar roots have no outgoing edges. -/
def State.freeze (state : State) (roots : List Value) (mode : FreezeMode := .publication) : State :=
  { state with heap := state.heap.freeze (roots.filterMap Value.address?) mode }

end Silmaril.Languages.Starlark.Lists
