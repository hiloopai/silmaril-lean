module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.Copy.Selected.Defs
public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Allocation.Defs
public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.EmptyMain.Defs

@[expose] public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.Copy.Example

/-- Copy two entries through the common child tag of the first block. -/
def place : Sparse.Place := ⟨(1, 0), 1, 2⟩

def root : Sparse.Item :=
  { Example18.Entry.Allocation.root 0 with
    entries := fun off => if off = 0 ∨ off = 1 then some ⟨.initialized, .active⟩ else none }

def child (conflicted : Bool) : Sparse.Item :=
  ⟨⟨1, [0], none, .disabled⟩,
    fun off => if off = 0 ∨ off = 1 then some ⟨.initialized, .reserved conflicted⟩ else none⟩

def tree (conflicted : Bool) : Sparse.Tree := [root, child conflicted]

/-- The source uses the inactive-conflict allowance and a literal poison byte.
An independent allocation carries a third public observation. -/
def state (source : Bool) : Sparse.State :=
  ⟨fun loc => if loc = (1, 0) then some (if source then .poison else .integer 7)
    else if loc = (1, 1) then some (.integer 12)
    else if loc = (2, 0) then some (.integer 37) else none,
    fun b => if b = 1 then some (tree source)
      else if b = 2 then some [Example18.Entry.Allocation.root 2] else none,
    [0], 3, 1⟩

def maps : Maps := { Maps.empty with tags := Iris.Std.insert ∅ 1 .publicTag }

/-- The two scalars returned by a physical read of the fixture. -/
def value (c : Bool) : Sparse.Value := [if c then .poison else .integer 7, .integer 12]

/-- A copy through the root reads the child from its foreign side. -/
def freezePlace : Sparse.Place := ⟨(1, 0), 0, 2⟩

def freezeRoot : Sparse.Item :=
  { root with entries := fun off =>
      if off = 2 then some ⟨.initialized, .active⟩ else root.entries off }

def freezeChild (perm : Permission) : Sparse.Item :=
  { child false with entries := fun off =>
      if off = 0 then some ⟨.initialized, perm⟩
      else if off = 1 ∨ off = 2 then some ⟨.initialized, .frozen⟩ else none }

def freezeTree (perm : Permission) : Sparse.Tree := [freezeRoot, freezeChild perm]

def privateValue (source : Bool) : Sparse.Scalar := .integer (if source then 66 else 55)

/-- The child represents public values at offsets one and two. A private
local root at block three carries distinct target and source bytes. -/
def freezeState (source : Bool) (perm : Permission) : Sparse.State :=
  { state source with
      heap := fun loc => if loc = (3, 0) then some (privateValue source)
        else if loc = (1, 2) then some (.integer 25) else (state source).heap loc
      blocks := replaceBlock (replaceBlock (state source).blocks 1 (freezeTree perm)) 3
        [Example18.Entry.Allocation.root 3]
      nextTag := 4 }

def freezeBytes : HeapView.Contents :=
  Iris.Std.insert (TagView.Mixed.byteAt 2 (.integer 25)) 1 (.integer 12)

def freezePublicView : HeapView.Map := Iris.Std.insert ∅ (1, 1) freezeBytes

def privateBytes (source : Bool) : HeapView.Contents := TagView.Mixed.byteAt 0 (privateValue source)

def freezeView (source : Bool) : HeapView.Map :=
  Iris.Std.insert freezePublicView (3, 3) (privateBytes source)

def freezePublicTags : TagView.Table := Iris.Std.insert (Iris.Std.insert ∅ 0 .publicTag) 1 .publicTag

def freezeTags : TagView.Table := Iris.Std.insert freezePublicTags 3 .localTag

def freezeMaps : Maps :=
  { Maps.empty with tags := freezeTags, target := freezeView false, source := freezeView true }

open CallResource.Simulation.Guarded.EmptyMain
  (protectedState protectedTags views calls address rootTag writerTag protector)

/-- Read the prologue's protected allocation through its public root. -/
def reservedCopyPlace : Sparse.Place := ⟨address, rootTag, 1⟩

def reservedWriter : Sparse.Item := Entry.reservedChild [rootTag] writerTag protector address.2

def conflictedWriter : Sparse.Item :=
  { reservedWriter with entries := fun off =>
      if off = address.2 then some ⟨.initialized, .reserved true⟩ else reservedWriter.entries off }

def conflictedTree : Sparse.Tree := [Entry.Allocation.root rootTag, conflictedWriter]

def conflictedBlocks : Sparse.Blocks := replaceBlock protectedState.blocks address.1 conflictedTree

/-- The source has already taken the physical public read once. -/
def conflictedState : Sparse.State := { protectedState with blocks := conflictedBlocks }

def reservedMaps : Maps :=
  { Maps.empty with calls := calls, tags := protectedTags, target := views, source := views }

open CallResource.Simulation.Guarded.External.Frame (Let fillPool)

/-- Slot one binds and returns the copied value. Slot zero has already
returned and stays in the pool throughout the example. -/
def copyLet : Let := ⟨some "byte", .var "byte"⟩

def copyPool : Example18.Pool :=
  ⟨[.inr (.val [.integer 41]), .inl (.copy (.place reservedCopyPlace))], protectedState⟩

def copyStart : Example18.Pool := fillPool [copyLet] 1 copyPool

def copyResult : Example18.Pool := Selected.returned [copyLet] 1 copyPool [.poison] conflictedState

def copyDone : Example18.Pool := copyPool.replace 1 (.inr (.val [.poison])) conflictedState

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.Copy.Example
