module

public import Silmaril.Prelude.Bytes.Defs
public import Silmaril.Prelude.PossibleString.Basic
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

def point (s : Segment) : PossibleString.Point UInt8 :=
  fun position => match s.read? position with
    | some value => {value}
    | none => ∅

end Segment

def Ordered : List Segment → Prop
  | [] => True
  | head :: tail => (∀ child ∈ tail, head.stop ≤ child.start) ∧ Ordered tail

inductive Shape where
  | empty
  | leaf (segment : Segment)
  | node (left right : Shape)

namespace Shape

def segments : Shape → List Segment
  | .empty => []
  | .leaf segment => [segment]
  | .node left right => left.segments ++ right.segments

end Shape

structure Tree where
  shape : Shape
  ordered : Ordered shape.segments

namespace Tree

def segments (tree : Tree) : List Segment := tree.shape.segments

def empty : Tree := ⟨.empty, trivial⟩

def singleton (segment : Segment) : Tree := ⟨.leaf segment, by simp [Shape.segments, Ordered]⟩

/-! Checked construction is the entry point for callers that have a candidate ordered shape. -/
def checked (shape : Shape) (h : Ordered shape.segments) : Tree := ⟨shape, h⟩

def node (left right : Tree) (h : Ordered (left.segments ++ right.segments)) : Tree :=
  ⟨.node left.shape right.shape, by simpa [segments, Shape.segments] using h⟩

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
  | .node left right, position =>
    match lookupShape left position with
    | some result => some result
    | none => lookupShape right position

def lookupList : List Segment → Nat → Option (Segment × Nat)
  | [], _ => none
  | segment :: rest, position =>
    if segment.contains position then some (segment, segment.localOffset position)
    else lookupList rest position

def lookup (tree : Tree) (position : Nat) : Option (Segment × Nat) :=
  lookupShape tree.shape position

def read? (tree : Tree) (position : Nat) : Option UInt8 :=
  match tree.lookup position with
  | none => none
  | some (segment, offset) => segment.bytes.get? offset

def point (tree : Tree) : PossibleString.Point UInt8 :=
  fun position => {value | ∃ segment ∈ tree.segments, value ∈ segment.point position}

def flatten (tree : Tree) : List (Nat × KBytes) :=
  tree.segments.map (fun segment => (segment.start, segment.bytes))

def interval (start length : Nat) : Set Nat :=
  {position | start ≤ position ∧ position < start + length}

end Tree

end Silmaril.PackedTree
