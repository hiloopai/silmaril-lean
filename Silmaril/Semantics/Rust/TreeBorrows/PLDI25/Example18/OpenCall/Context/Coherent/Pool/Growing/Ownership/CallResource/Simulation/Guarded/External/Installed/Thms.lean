module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.External.Defs
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.External.Client

public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.External

open Iris Iris.BI
open Example18.OpenCall (ScalarRel Program)
open Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership
open Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation

variable {GF : BundledGFunctors} [CallResource.Resource GF] [TagView.Resource GF] [HeapView.Resource GF]
local bi (IProp GF)

/-- Observe an actual installed protected return and retain the two live protectors. -/
theorem protected_f_finite_return {scalar : ScalarRel} {calls : CallResource.Table}
    {call : CallId} {payload : CallResource.Payload} {loc publicLoc : Location}
    {tag publicTag : Sparse.NumericTag} {target source : Program} {xt xs : String}
    {kinds : TagView.Table} {mt ms : HeapView.Map} {oldT oldS : Sparse.Scalar}
    {p : Position WritePhase} {n : Nat} {last : Example18.Pool} {result : Source.Result}
    (ensures : CallResource.Ensures payload tag loc)
    (separateT : TagView.Mixed.PrivateSeparated kinds mt tag loc.1) (separateS : TagView.Mixed.PrivateSeparated kinds ms tag loc.1)
    (phase : p.phase = ⟨kinds, mt, ms, .reserved, oldT, oldS⟩)
    (lookT : target "f" = some (storeThenReturn xt loc tag 0))
    (lookS : source "f" = some (storeThenReturn xs loc tag 10))
    (atCall : (identitySite "f").callAt p (.val [.pointer publicLoc publicTag]) (.val [.pointer publicLoc publicTag]))
    (run : Concurrent.PoolSteps (Activation.Step target) p.target (List.replicate n p.slot) last)
    (returned : last.threads[p.slot]? = some (.inr result))
    (initial : ⊢ |==> ∃ names : Names,
      Input (Activation.Step source) (writeWorld (GF := GF) names scalar calls)
        (writerResources names call payload loc tag) p ∗ TagView.Fragment names.tags publicTag .publicTag) :
    ∃ sourceEnd vs, Replay (Activation.Step source) p.slot p.source sourceEnd ∧
      sourceEnd.threads[p.slot]? = some (.inr vs) ∧ publicObservation result vs ∧
      CallResource.ProtectedAt last.state call tag loc ∧ CallResource.ProtectedAt sourceEnd.state call tag loc :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.External.protected_f_finite_return
    ensures separateT separateS phase lookT lookS atCall run returned initial

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.External
