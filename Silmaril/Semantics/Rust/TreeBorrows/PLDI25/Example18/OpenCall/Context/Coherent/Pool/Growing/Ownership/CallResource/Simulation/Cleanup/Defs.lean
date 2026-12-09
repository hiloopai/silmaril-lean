module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Defs
public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Suffix.Defs

@[expose] public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Cleanup

open Iris Iris.Algebra
open Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership
open Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource

attribute [local instance] lexOrd

def callEntry (call : CallId) (payload : Payload) : Table := Iris.Std.insert ∅ call payload

def writerPayload (tag : Sparse.NumericTag) (entries : ProtectionMap) : Payload :=
  Iris.Std.insert ∅ tag entries

def writerView (tag : Sparse.NumericTag) (loc : Location) (value : Sparse.Scalar) : HeapView.Map :=
  TagView.Mixed.writeByte ∅ tag loc value

/-- The cleanup slice with all heap bytes public and no represented heaplets.
The tag table may still contain persistent published tags. -/
def PublicWorld {GF : BundledGFunctors} [CallResource.Resource GF]
    [TagView.Resource GF] [HeapView.Resource GF] (names : Names)
    (scalar : OpenCall.ScalarRel) (table : Table) (tags : TagView.Table)
    (t s : Sparse.State) : IProp GF :=
  World names scalar table tags ∅ ∅ t s

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Cleanup
