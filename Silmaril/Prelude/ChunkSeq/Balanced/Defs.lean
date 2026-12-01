module

public import Init.Data.Array.Basic

/-! Canonical left-packed binary trees, with either one value per node or one full array per
node plus a partial tail. Right-packed sequences store the same trees in reverse order. -/

@[expose] public section
namespace Silmaril.ChunkSeq.Balanced

universe u
variable {α : Type u}

inductive Side where
  | left
  | right

def Side.orient (side : Side) (items : List α) : List α :=
  match side with
  | .left => items
  | .right => items.reverse

def Side.index? (side : Side) (size index : Nat) : Option Nat :=
  if index < size then
    some (match side with | .left => index | .right => size - 1 - index)
  else none

inductive Tree (α : Type u) where
  | empty
  | node (size : Nat) (left : Tree α) (value : α) (right : Tree α)

namespace Tree

def size : Tree α → Nat
  | .empty => 0
  | .node count _ _ _ => count

def toListAcc : Tree α → List α → List α
  | .empty, suffix => suffix
  | .node _ left value right, suffix => left.toListAcc (value :: right.toListAcc suffix)

def toList (tree : Tree α) : List α := tree.toListAcc []

/-- A perfect tree becomes the new left child. Otherwise the left child is already full
and insertion follows only the right spine. -/
def push : Tree α → α → Tree α
  | .empty, item => .node 1 .empty item .empty
  | .node count left value right, item =>
    if left.size == right.size then .node (count + 1) (.node count left value right) item .empty
    else .node (count + 1) left value (right.push item)

def ofList (items : List α) : Tree α := items.foldl push .empty

/-- Read the tree in logical order for the chosen packing side. -/
def toListOn (tree : Tree α) (side : Side) : List α := side.orient tree.toList

/-- Build from logical order for the chosen packing side. -/
def ofListOn (side : Side) (items : List α) : Tree α := ofList (side.orient items)

def get? : Tree α → Nat → Option α
  | .empty, _ => none
  | .node _ left value right, index =>
    if index < left.size then left.get? index
    else if index == left.size then some value
    else right.get? (index - left.size - 1)

/-- Collect items at logical positions [offset, offset+count) into suffix, using
    cached `size` to skip disjoint subtrees entirely.  O(k + log N) where k is
    the window size and N is the tree size; avoids entering subtrees wholly
    outside [offset, offset+count). -/
def windowAcc : Tree α → Nat → Nat → List α → List α
  | .empty, _, _, suffix => suffix
  | .node _ left value right, offset, count, suffix =>
    if count = 0 then suffix
    else
      let ls := left.size
      if offset > ls then
        -- Window starts after the split value: skip left and value, recurse right.
        windowAcc right (offset - ls - 1) count suffix
      else if offset + count ≤ ls then
        -- Window ends before the split value: skip value and right, recurse left.
        windowAcc left offset count suffix
      else
        -- Window spans the split: collect right tail, prepend value, collect left prefix.
        windowAcc left offset (ls - offset) (value :: windowAcc right 0 (offset + count - ls - 1) suffix)

/-- Rebuild the normal form in storage order, which is shared by both sides. -/
def canon (tree : Tree α) : Tree α := ofList tree.toList

/-- The tree is the normal form of its logical list for this side. -/
def Canonical (tree : Tree α) (side : Side := .left) : Prop :=
  tree = ofListOn side (tree.toListOn side)

def WellSized : Tree α → Prop
  | .empty => True
  | .node count left _ right =>
    count = left.size + 1 + right.size ∧ left.WellSized ∧ right.WellSized

end Tree

/-- Element-per-node sequence, packed on the chosen side and extended at the other end. -/
structure Seq (side : Side) (α : Type u) where
  val : Tree α
  property : val.Canonical side

namespace Seq

variable {side : Side}

def toList (seq : Seq side α) : List α := seq.val.toListOn side

def size (seq : Seq side α) : Nat := seq.val.size

def get? (seq : Seq side α) (index : Nat) : Option α :=
  match side.index? seq.size index with
  | none => none
  | some index => seq.val.get? index

end Seq

structure Chunks (α : Type u) where
  full : Tree (Array α)
  tail : Array α

namespace Chunks

def empty : Chunks α := ⟨.empty, #[]⟩

def toList (chunks : Chunks α) : List α :=
  (chunks.full.toList.flatMap Array.toList) ++ chunks.tail.toList

/-- `width` represents the positive chunk size `width + 1`. Full arrays enter the tree;
only the tail (empty when the length is a multiple of the chunk size) can be partial. -/
def push (width : Nat) (chunks : Chunks α) (item : α) : Chunks α :=
  let tail := chunks.tail.push item
  if tail.size == width + 1 then ⟨chunks.full.push tail, #[]⟩ else ⟨chunks.full, tail⟩

def ofList (width : Nat) (items : List α) : Chunks α := items.foldl (push width) empty

def toListOn (chunks : Chunks α) (side : Side) : List α := side.orient chunks.toList

def ofListOn (side : Side) (width : Nat) (items : List α) : Chunks α :=
  ofList width (side.orient items)

def size (width : Nat) (chunks : Chunks α) : Nat :=
  chunks.full.size * (width + 1) + chunks.tail.size

def get? (width : Nat) (chunks : Chunks α) (index : Nat) : Option α := do
  let chunkIndex := index / (width + 1)
  let localIndex := index % (width + 1)
  if chunkIndex == chunks.full.size then chunks.tail[localIndex]?
  else (← chunks.full.get? chunkIndex)[localIndex]?

def canon (width : Nat) (chunks : Chunks α) : Chunks α := ofList width chunks.toList

/-- The chunks are the normal form of their logical list for this side and width. -/
def Canonical (width : Nat) (chunks : Chunks α) (side : Side := .left) : Prop :=
  chunks = ofListOn side width (chunks.toListOn side)

def WellFormed (width : Nat) (chunks : Chunks α) : Prop :=
  chunks.full.WellSized ∧ (∀ items ∈ chunks.full.toList, items.size = width + 1) ∧
    chunks.tail.size < width + 1

end Chunks

/-- Fixed-size-chunk sequence. On the right-packed variant the partial tail in storage is
the first chunk in logical order. -/
structure Chunked (side : Side) (width : Nat) (α : Type u) where
  val : Chunks α
  property : val.Canonical width side

namespace Chunked

variable {side : Side} {width : Nat}

def toList (seq : Chunked side width α) : List α := seq.val.toListOn side

def size (seq : Chunked side width α) : Nat := seq.val.size width

def get? (seq : Chunked side width α) (index : Nat) : Option α :=
  match side.index? seq.size index with
  | none => none
  | some index => seq.val.get? width index

end Chunked

end Silmaril.ChunkSeq.Balanced
