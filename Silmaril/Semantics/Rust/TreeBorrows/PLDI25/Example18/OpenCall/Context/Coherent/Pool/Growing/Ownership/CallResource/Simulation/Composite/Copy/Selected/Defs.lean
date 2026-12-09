module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.Copy.Defs
public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.External.Frame.Defs

@[expose] public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.Copy.Selected

open Iris Iris.BI
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.External.Frame (Let fillPool)
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.Copy (WithReadPublicHeap)

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation

/-- Replug the value from the copy at the selected slot, keeping the existing
evaluation frames and all other slots. -/
def returned (frames : List Let) (i : Nat) (pool : Example18.Pool)
    (value : Sparse.Value) (state : Sparse.State) : Example18.Pool :=
  fillPool frames i (pool.replace i (.inr (.val value)) state)

variable {GF : BundledGFunctors}
  [CallResource.Resource GF] [TagView.Resource GF] [HeapView.Resource GF]
  [Program.Resource GF] [CallResource.Public.Resource GF] [Taint.Resource GF]

local bi (IProp GF)

/-- The read-mode interpretation at the actual pools, with the WF facts used
for copy existence and restored by the physical copy matcher. -/
def world {Phase : Type} (names : Composite.Names) (target source : Program.Table)
    (scalar : OpenCall.ScalarRel) (maps : Composite.Maps) : Assertion GF Phase :=
  fun pos => iprop(⌜Source.StateWF pos.target.state ∧ Source.StateWF pos.source.state⌝ ∗
    WithReadPublicHeap names target source scalar maps pos.target.state pos.source.state)

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.Copy.Selected
