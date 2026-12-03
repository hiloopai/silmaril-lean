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

structure Tree where
  segments : List Segment
  ordered : Ordered segments

namespace Tree

def empty : Tree := ⟨[], trivial⟩

def singleton (segment : Segment) : Tree := ⟨[segment], by simp [Ordered]⟩

/-! Checked construction is the entry point for callers that have a candidate ordered map. -/
def checked (segments : List Segment) (h : Ordered segments) : Tree := ⟨segments, h⟩

def footprint (tree : Tree) : Set Nat :=
  {position | ∃ segment ∈ tree.segments, segment.contains position}

def contains (tree : Tree) (position : Nat) : Prop := position ∈ tree.footprint

def lookupList : List Segment → Nat → Option (Segment × Nat)
  | [], _ => none
  | segment :: rest, position =>
    if segment.contains position then some (segment, segment.localOffset position)
    else lookupList rest position

def lookup (tree : Tree) (position : Nat) : Option (Segment × Nat) :=
  lookupList tree.segments position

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
