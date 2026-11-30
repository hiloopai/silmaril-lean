module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Defs

/-!
# Addressed reads in PLDI 2025 Tree Borrows

The Zenodo archive uses an allocation tree with a sparse permission map at each node.
Here a live block has a tree at each integer offset, including offsets absent from the
heap. Each tree gives effective permissions (including lazy defaults) at that offset.
In a coherent block, all offset trees have the same ordered tags and protectors.
The heap is independent of the permission state and contains archive scalars.
See `expr_semantics.v:read_mem` and `bor_semantics.v:CopyIS, ZeroCopyIS`.
-/

public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25

abbrev Block := Nat
abbrev Location := Block × Int

structure Place where
  location : Location
  tag : Tag
  size : Nat
  deriving DecidableEq, Repr

/-- The archive's half-open range, enumerated in increasing address order. -/
@[expose] def Place.locations (place : Place) : List Location :=
  (List.range place.size).map fun (i : Nat) => (place.location.1, place.location.2 + (i : Int))

inductive Scalar where
  | poison
  | integer (value : Int)
  | pointer (location : Location) (tag : Tag)
  | function (name : String)
  | callId (call : CallId)
  deriving DecidableEq, Repr

abbrev Value := List Scalar
abbrev Heap := Location → Option Scalar
abbrev Forest := Location → Option Tree

/-- Read the scalars at the addressed locations in order. A missing cell fails the copy.
The empty range reads the empty value at any address. -/
@[expose] def Heap.read (heap : Heap) (place : Place) : Option Value :=
  place.locations.mapM heap

@[expose] def Tree.ReadWellFormed (tree : Tree) : Prop :=
  ∀ node ∈ tree, node.perm.WellFormed

/-- Effective permissions at all offsets of every allocation satisfy `lazy_perm_wf`. -/
@[expose] def Forest.ReadWellFormed (forest : Forest) : Prop :=
  ∀ loc tree, forest loc = some tree → tree.ReadWellFormed

/-- A live block's ordered node metadata is independent of the offset. The option also
distinguishes an absent block from a live one. -/
@[expose] def Forest.Coherent (forest : Forest) : Prop :=
  ∀ block (a b : Int),
    (forest (block, a)).map (List.map fun n => (n.tag, n.protector)) =
    (forest (block, b)).map (List.map fun n => (n.tag, n.protector))

/-- Apply an ordinary read at one offset, checking both the block and the access tag. -/
@[expose] def Forest.readAt (forest : Forest) (calls : List CallId) (tag : Tag)
    (loc : Location) : Option Tree :=
  (forest loc).bind fun tree => tree.applyAccess calls tag .read

/-- A range update succeeds exactly when every covered offset accepts the read.
The return value changes only permissions in the range. An empty range bypasses all
borrow checks, as in `ZeroCopyIS`. -/
@[expose] def Forest.read (forest : Forest) (calls : List CallId) (place : Place) :
    Option Forest :=
  if place.locations.all (fun loc => (forest.readAt calls place.tag loc).isSome) then
    some fun loc =>
      if loc ∈ place.locations then forest.readAt calls place.tag loc else forest loc
  else none

structure AddressedState where
  heap : Heap
  forest : Forest
  calls : List CallId
  nextTag : Nat
  nextCall : CallId

/-- The state hypotheses used here are coherence of the per-offset representation
and the permission invariant needed for read persistence. -/
@[expose] def AddressedState.ReadWellFormed (state : AddressedState) : Prop :=
  state.forest.Coherent ∧ state.forest.ReadWellFormed

/-- Successful copy preserves the heap, active calls and freshness counters. Failure
models the absence of a `CopyBS`/borrow step. -/
@[expose] def AddressedState.copy (state : AddressedState) (place : Place) :
    Option (Value × AddressedState) := do
  let value ← state.heap.read place
  let forest ← state.forest.read state.calls place
  return (value, { state with forest })

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25
