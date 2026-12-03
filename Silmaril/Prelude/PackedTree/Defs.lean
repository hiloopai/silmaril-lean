module

public import Silmaril.Prelude.Bytes.Defs
public import Init.Data.List.Basic
public import Mathlib.Data.Set.Basic

@[expose] public section

namespace Silmaril.PackedTree

/-! Ordered sparse segments over absolute natural coordinates.  Each segment keeps its
packed `KBytes` payload.  Starts may have holes and equal adjacent boundaries. -/

structure Segment where
  start : Nat
  bytes : KBytes
  positive : 0 < bytes.len
  wellFormed : bytes.wf = true

namespace Segment

def length (s : Segment) : Nat := s.bytes.len

def stop (s : Segment) : Nat := s.start + s.length

def contains (s : Segment) (position : Nat) : Prop :=
  s.start ≤ position ∧ position < s.stop

instance (s : Segment) (position : Nat) : Decidable (s.contains position) :=
  inferInstanceAs (Decidable (s.start ≤ position ∧ position < s.stop))

def localOffset (s : Segment) (position : Nat) : Nat := position - s.start

def read? (s : Segment) (position : Nat) : Option UInt8 :=
  if _h : s.contains position then s.bytes.get? (s.localOffset position) else none

end Segment

def Ordered : List Segment → Prop
  | [] => True
  | head :: tail => (∀ child ∈ tail, head.stop ≤ child.start) ∧ Ordered tail

inductive Shape where
  | empty
  | leaf (segment : Segment)
  | node (left right : Shape) (split : Nat)

namespace Shape

def segments : Shape → List Segment
  | .empty => []
  | .leaf segment => [segment]
  | .node left right _ => left.segments ++ right.segments

def Valid : Shape → Prop
  | .empty => True
  | .leaf _ => True
  | .node left right split =>
      left.Valid ∧ right.Valid ∧
        (∀ segment ∈ left.segments, segment.stop ≤ split) ∧
        (∀ segment ∈ right.segments, split ≤ segment.start)

end Shape

structure Tree where
  shape : Shape
  valid : shape.Valid

namespace Tree

def segments (tree : Tree) : List Segment := tree.shape.segments

def empty : Tree := ⟨.empty, trivial⟩

def singleton (segment : Segment) : Tree := ⟨.leaf segment, trivial⟩

/-! Checked construction stores the split and both subtree routing bounds. -/
def checkedNode (left right : Tree) (split : Nat)
    (leftBound : ∀ segment ∈ left.segments, segment.stop ≤ split)
    (rightBound : ∀ segment ∈ right.segments, split ≤ segment.start) : Tree :=
  ⟨.node left.shape right.shape split,
    ⟨left.valid, right.valid, leftBound, rightBound⟩⟩

def node (left right : Tree) (split : Nat)
    (leftBound : ∀ segment ∈ left.segments, segment.stop ≤ split)
    (rightBound : ∀ segment ∈ right.segments, split ≤ segment.start) : Tree :=
  checkedNode left right split leftBound rightBound

def join? (left right : Tree) (split : Nat) : Option Tree :=
  if hleft : ∀ segment ∈ left.segments, segment.stop ≤ split then
    if hright : ∀ segment ∈ right.segments, split ≤ segment.start then
      some (checkedNode left right split hleft hright)
    else none
  else none

def footprint (tree : Tree) : Set Nat :=
  {position | ∃ segment ∈ tree.segments, segment.contains position}

def contains (tree : Tree) (position : Nat) : Prop := position ∈ tree.footprint

instance (tree : Tree) (position : Nat) : Decidable (tree.contains position) :=
  inferInstanceAs (Decidable (∃ segment ∈ tree.segments, segment.contains position))

def contains? (tree : Tree) (position : Nat) : Bool := decide (tree.contains position)

def lookupShape : Shape → Nat → Option (Segment × Nat)
  | .empty, _ => none
  | .leaf segment, position =>
    if segment.contains position then some (segment, segment.localOffset position) else none
  | .node left right split, position =>
    if position < split then lookupShape left position else lookupShape right position

def lookup (tree : Tree) (position : Nat) : Option (Segment × Nat) :=
  lookupShape tree.shape position

def lookupList : List Segment → Nat → Option (Segment × Nat)
  | [], _ => none
  | segment :: rest, position =>
    if segment.contains position then some (segment, segment.localOffset position)
    else lookupList rest position

def read? (tree : Tree) (position : Nat) : Option UInt8 :=
  match tree.lookup position with
  | none => none
  | some (segment, offset) => segment.bytes.get? offset

def flatten (tree : Tree) : List (Nat × KBytes) :=
  tree.segments.map (fun segment => (segment.start, segment.bytes))

def interval (start length : Nat) : Set Nat :=
  {position | start ≤ position ∧ position < start + length}

end Tree

end Silmaril.PackedTree
