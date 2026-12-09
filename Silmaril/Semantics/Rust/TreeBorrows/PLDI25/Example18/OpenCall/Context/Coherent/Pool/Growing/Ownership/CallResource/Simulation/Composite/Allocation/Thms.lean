module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.Defs
public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Allocation.Defs
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.Allocation.Resource

public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite

open Example18
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership
open Iris Iris.BI Iris.Std.PartialMap
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Allocation (cell withCell)

attribute [local instance] lexOrd

variable {GF : BundledGFunctors} [CallResource.Resource GF] [TagView.Resource GF] [HeapView.Resource GF]
  [CallResource.Simulation.Program.Resource GF] [CallResource.Public.Resource GF] [Taint.Resource GF]
local bi (IProp GF)

/-- Restore the composite after any actual target scalar allocation.
The related source selects the same fresh address and numeric root tag. -/
theorem alloc_public (names : Names)
    {targetProgram sourceProgram : CallResource.Simulation.Program.Table}
    {scalar : OpenCall.ScalarRel} {maps : Maps} {t s next : Sparse.State} {place : Sparse.Place}
    (actual : Entry.Allocation.Head (CallResource.Simulation.Program.denote targetProgram)
      (.alloc 1) t (.place place) next [])
    (poison : scalar .poison .poison) (frame : IProp GF) :
    ⊢ WithPublicHeap names targetProgram sourceProgram scalar maps t s ∗ frame ==∗
      ∃ back : Sparse.State,
        ⌜Entry.Allocation.Head (CallResource.Simulation.Program.denote sourceProgram)
          (.alloc 1) s (.place place) back []⌝ ∗
        WithPublicHeap names targetProgram sourceProgram scalar
          { maps with tags := Iris.Std.insert maps.tags place.tag .publicTag } next back ∗
        TagView.Fragment names.borrow.tags place.tag .publicTag ∗ frame :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.Allocation.alloc_public names actual poison frame

/-- Restore the composite through allocation and the checked initializing
stores to the new roots. The initial scalars carry their public resources. -/
theorem alloc_public_initialized (names : Names)
    {targetProgram sourceProgram : CallResource.Simulation.Program.Table}
    {scalar : OpenCall.ScalarRel} {maps : Maps} {t s : Sparse.State}
    {b : Block} {vt vs : Sparse.Scalar}
    (actual : Entry.Allocation.Head (CallResource.Simulation.Program.denote targetProgram)
      (.alloc 1) t (.place (cell t b)) (withCell t b .poison) [])
    (project : PublicScalar.Observation vt vs → scalar vt vs) (frame : IProp GF) :
    ⊢ WithPublicHeap names targetProgram sourceProgram scalar maps t s ∗
        PublicScalar.Related names.borrow.tags names.publicCalls vt vs ∗ frame ==∗
      ⌜Entry.Allocation.Head (CallResource.Simulation.Program.denote sourceProgram)
          (.alloc 1) s (.place (cell t b)) (withCell s b .poison) [] ∧
        Entry.Allocation.Head (CallResource.Simulation.Program.denote targetProgram)
          (.write (.place (cell t b)) (.val [vt])) (withCell t b .poison)
          (.val [.poison]) (withCell t b vt) [] ∧
        Entry.Allocation.Head (CallResource.Simulation.Program.denote sourceProgram)
          (.write (.place (cell t b)) (.val [vs])) (withCell s b .poison)
          (.val [.poison]) (withCell s b vs) []⌝ ∗
      WithPublicHeap names targetProgram sourceProgram scalar
        { maps with tags := Iris.Std.insert maps.tags t.nextTag .publicTag }
        (withCell t b vt) (withCell s b vs) ∗
      TagView.Fragment names.borrow.tags t.nextTag .publicTag ∗ frame :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.Allocation.alloc_public_initialized names actual project frame

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite
