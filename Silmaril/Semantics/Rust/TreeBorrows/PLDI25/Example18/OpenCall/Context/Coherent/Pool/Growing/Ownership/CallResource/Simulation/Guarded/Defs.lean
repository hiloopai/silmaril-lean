module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.Body.Defs
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.Operator

@[expose] public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded

open Iris Iris.OFE Iris.BI

variable {GF : BundledGFunctors} {Phase : Type}

local bi (IProp GF)

instance layer_mono (targetStep sourceStep : Step) (world localResources post rec : Assertion GF Phase) :
    BIMonoPred (layer targetStep sourceStep world localResources post rec) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.layer_mono targetStep sourceStep world localResources post rec

instance body_contractive (targetStep sourceStep : Step) (world localResources post : Assertion GF Phase) :
    Contractive (body targetStep sourceStep world localResources post) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.body_contractive targetStep sourceStep world localResources post

/-- The guarded paired-step judgment at a fixed postcondition. -/
def Sim (targetStep sourceStep : Step) (world localResources post : Assertion GF Phase) :
    Assertion GF Phase :=
  fixpoint (body targetStep sourceStep world localResources post)

open TagView.Mixed (activateKind writeByte)

/-- The write adapter changes table and fragment indices as one phase. -/
structure WritePhase where
  kinds : TagView.Table
  targetView : HeapView.Map
  sourceView : HeapView.Map
  kind : TagView.Kind
  targetByte : Sparse.Scalar
  sourceByte : Sparse.Scalar

def WritePhase.activate (phase : WritePhase) (tag : Sparse.NumericTag) (loc : Location)
    (targetValue sourceValue : Int) : WritePhase :=
  ⟨activateKind phase.kinds tag, writeByte phase.targetView tag loc (.integer targetValue),
    writeByte phase.sourceView tag loc (.integer sourceValue), .active,
    .integer targetValue, .integer sourceValue⟩

variable [CallResource.Resource GF] [TagView.Resource GF] [HeapView.Resource GF]

def writeWorld (names : Simulation.Names) (scalar : OpenCall.ScalarRel)
    (calls : CallResource.Table) : Assertion GF WritePhase :=
  fun p => Simulation.World names scalar calls p.phase.kinds p.phase.targetView p.phase.sourceView
    p.target.state p.source.state

def writerResources (names : Simulation.Names) (call : CallId) (payload : CallResource.Payload)
    (loc : Location) (tag : Sparse.NumericTag) : Assertion GF WritePhase :=
  fun p => iprop(CallResource.Fragment names.calls call payload ∗
    Simulation.Writer names p.phase.kind loc tag p.phase.targetByte p.phase.sourceByte)

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded
