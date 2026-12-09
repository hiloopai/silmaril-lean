module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Cleanup.EmptyMain.Copy.Defs
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Cleanup.EmptyMain.Copy

public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Cleanup.EmptyMain

open Example18
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Cleanup (callEntry)
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Program renaming Resource → ProgramResource
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Program (denote)
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.EmptyMain (address rootTag protector written)
open Iris Iris.BI

attribute [local instance] lexOrd

variable {GF : BundledGFunctors} [CallResource.Resource GF] [TagView.Resource GF] [HeapView.Resource GF]
local bi (IProp GF)

/-- Physically dereference and copy through the new public root. The copy
returns the old pointer's public tag and frames the earlier observation
and full empty call fragment. -/
theorem publication_pointer_copy [ProgramResource GF] [CallResource.Public.Resource GF] [Taint.Resource GF] :
    ⊢ |==> ∃ names : Composite.Names,
      Composite.WithPublicHeap (GF := GF) names (entryTable 0) (entryTable 10) Eq
        { Composite.Maps.empty with
          calls := callEntry protector ∅
          tags := Iris.Std.insert publishedTags (written 0).nextTag .publicTag }
        pointerExtension pointerExtension ∗
      CallResource.Fragment names.borrow.calls protector ∅ ∗
      TagView.Fragment names.borrow.tags rootTag .publicTag ∗
      PublicScalar.At names.borrow.tags names.publicCalls pointerExtension pointerExtension address ∗
      ⌜Source.Steps (Entry.Scheduled.Head (denote (entryTable 0))) 2 pointerCopyCode pointerExtension
          (.val [.pointer address rootTag]) pointerExtension ∧
        Source.Steps (Entry.Scheduled.Head (denote (entryTable 10))) 2 pointerCopyCode pointerExtension
          (.val [.pointer address rootTag]) pointerExtension ∧
        pointerExtension.heap address = some (.integer 0)⌝ :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Cleanup.EmptyMain.publication_pointer_copy

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Cleanup.EmptyMain
