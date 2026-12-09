module

public import Iris.Instances.Lib.GhostMap
public import Iris.Std.HeapInstances
public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.Dynamic.Defs

@[expose] public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.HeapView

open Iris Iris.Algebra Iris.Std.PartialMap

attribute [local instance] lexOrd

abbrev Key := Sparse.NumericTag × Block
abbrev OffsetMap (V : Type) := Std.ExtTreeMap Int V compare
abbrev ViewMap (V : Type) := Std.ExtTreeMap Key V compare
abbrev Contents := OffsetMap Sparse.Scalar
abbrev Map := ViewMap Contents
abbrev Resource (GF : BundledGFunctors) := GhostMapG GF Key Contents ViewMap

/-- The part of the authoritative source view represented by private heaplets.
Each tracked block has a single tag view. Every represented offset agrees with
the physical heap. -/
structure Projects (m : Map) (s : Sparse.State) : Prop where
  scalar {tag : Sparse.NumericTag} {block : Block} {bytes : Contents}
      {off : Int} {value : Sparse.Scalar} : get? m (tag, block) = some bytes →
    get? bytes off = some value → s.heap (block, off) = some value
  unique {tag other : Sparse.NumericTag} {block : Block} {bytes rest : Contents} : get? m (tag, block) = some bytes →
    get? m (other, block) = some rest → tag = other

def byte (value : Sparse.Scalar) : Contents :=
  Iris.Std.PartialMap.insert (∅ : Contents) (0 : Int) value

def writeByte (m : Map) (block : Block) (tag : Sparse.NumericTag) (value : Sparse.Scalar) : Map :=
  Iris.Std.PartialMap.insert m (tag, block) (byte value)

variable {GF : BundledGFunctors} [Resource GF]

local bi (IProp GF)

/-- Full source heap-view authority, with its interpretation in the physical heap. -/
def Interpreted (γ : GName) (m : Map) (s : Sparse.State) : IProp GF :=
  iprop(⌜Projects m s⌝ ∗ ghost_map_auth γ (.own 1) m)

/-- A full local view and its current physical slot assignment. -/
def OwnByte (γ : GName) (view : HeapletView) (assigned : Assignment) (i : Nat)
    (block : Block) (tag : Sparse.NumericTag) (value : Sparse.Scalar) (s : Sparse.State) : IProp GF :=
  iprop(⌜LocalByte view assigned i block tag value s⌝ ∗
    ghost_map_elem γ (.own 1) (tag, block) (byte value))

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.HeapView
