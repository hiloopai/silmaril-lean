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
  | node (left right : Shape) (leftStop rightStart : Nat)

namespace Shape

def segments : Shape → List Segment
  | .empty => []
  | .leaf segment => [segment]
  | .node left right _ _ => left.segments ++ right.segments

def Valid : Shape → Prop
  | .empty => True
  | .leaf _ => True
  | .node left right leftStop rightStart =>
      left.Valid ∧ right.Valid ∧
        leftStop ≤ rightStart ∧
        (∀ segment ∈ left.segments, segment.stop ≤ leftStop) ∧
        (∀ segment ∈ right.segments, rightStart ≤ segment.start)

end Shape

structure Tree where
  shape : Shape
  valid : shape.Valid

namespace Tree

def segments (tree : Tree) : List Segment := tree.shape.segments

def empty : Tree := ⟨.empty, trivial⟩

def singleton (segment : Segment) : Tree := ⟨.leaf segment, trivial⟩

/-! Checked construction stores the split and both subtree routing bounds. -/
def checkedNode (left right : Tree) (leftStop rightStart : Nat)
    (separated : leftStop ≤ rightStart)
    (leftBound : ∀ segment ∈ left.segments, segment.stop ≤ leftStop)
    (rightBound : ∀ segment ∈ right.segments, rightStart ≤ segment.start) : Tree :=
  ⟨.node left.shape right.shape leftStop rightStart,
    ⟨left.valid, right.valid, separated, leftBound, rightBound⟩⟩

def node (left right : Tree) (leftStop rightStart : Nat)
    (separated : leftStop ≤ rightStart)
    (leftBound : ∀ segment ∈ left.segments, segment.stop ≤ leftStop)
    (rightBound : ∀ segment ∈ right.segments, rightStart ≤ segment.start) : Tree :=
  checkedNode left right leftStop rightStart separated leftBound rightBound

def join? (left right : Tree) (leftStop rightStart : Nat) : Option Tree :=
  if hsep : leftStop ≤ rightStart then
    if hleft : ∀ segment ∈ left.segments, segment.stop ≤ leftStop then
      if hright : ∀ segment ∈ right.segments, rightStart ≤ segment.start then
        some (checkedNode left right leftStop rightStart hsep hleft hright)
      else none
    else none
  else none

def footprint (tree : Tree) : Set Nat :=
  {position | ∃ segment ∈ tree.segments, segment.contains position}

def contains (tree : Tree) (position : Nat) : Prop := position ∈ tree.footprint

instance (tree : Tree) (position : Nat) : Decidable (tree.contains position) :=
  inferInstanceAs (Decidable (∃ segment ∈ tree.segments, segment.contains position))

def lookupShape : Shape → Nat → Option (Segment × Nat)
  | .empty, _ => none
  | .leaf segment, position =>
    if segment.contains position then some (segment, segment.localOffset position) else none
  | .node left right _ rightStart, position =>
    if position < rightStart then lookupShape left position else lookupShape right position

def lookup (tree : Tree) (position : Nat) : Option (Segment × Nat) :=
  lookupShape tree.shape position

def contains? (tree : Tree) (position : Nat) : Bool := (tree.lookup position).isSome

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
