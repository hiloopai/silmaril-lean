module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.Copy.Selected.Defs
public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Cleanup.Defs

@[expose] public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.WriteCopy

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Example18
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.Copy
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Cleanup (callEntry writerPayload writerView)
open Iris Iris.BI Iris.Std.PartialMap

attribute [local instance] lexOrd

/-- The singleton represented writer and its call payload, with the registries
from the original composite. The physical heap may have other public bytes. -/
def writerMaps (base : Maps) (c : CallId) (entries : CallResource.ProtectionMap)
    (tag : Sparse.NumericTag) (loc : Location) (vt vs : Sparse.Scalar) : Maps :=
  { base with calls := callEntry c (writerPayload tag entries)
              target := writerView tag loc vt
              source := writerView tag loc vs }

/-- Publication turns the represented writer into a public tag and returns
the full strong payload. The physical call is still live. -/
def publishedMaps (base : Maps) (c : CallId) (payload : CallResource.Payload) (tag : Sparse.NumericTag) : Maps :=
  { base with calls := callEntry c payload
              tags := Iris.Std.insert base.tags tag .publicTag
              target := ∅
              source := ∅ }

variable {GF : BundledGFunctors} [CallResource.Resource GF] [TagView.Resource GF]
  [Program.Resource GF] [CallResource.Public.Resource GF] [Taint.Resource GF]

local bi (IProp GF)

/-- Resources retained outside the write rule's directional borrow world.
Their physical indices are opened and restored with that same world. -/
def PublicFrame (names : Composite.Names) (target source : Program.Table) (maps : Maps)
    (t s : Sparse.State) : IProp GF :=
  iprop(Program.TablesAt names.programs target source ∗
    CallResource.Public.InterpAt names.publicCalls names.borrow.calls maps.publicCalls t s ∗
    Taint.InterpAt names.taint maps.taint s ∗
    PublicHeap.Related names.borrow.tags names.publicCalls (heapletProjection s.blocks.layout maps.tags maps.target)
      (callProjection s.blocks.layout maps.calls) t s)

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.WriteCopy
