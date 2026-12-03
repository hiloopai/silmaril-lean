module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.EmptyMain.Defs
public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Defs
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.EmptyMain.Client
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.EmptyMain.Physical
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.EmptyMain.Resources

public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.EmptyMain

open Example18
open Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership
open Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.External (publicObservation)
open Iris Iris.Algebra Iris.BI Iris.Std.PartialMap

attribute [local instance] lexOrd

/-- The installed bodies have no free names beyond their formal parameters. -/
theorem installed_closed {value : Int} {name : String} {body : OpenCall.Function}
    (found : program value name = some body) :
    ∀ x ∈ OpenCall.Context.freeNames body.body, x = body.parameter :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.EmptyMain.installed_closed found

/-- Execute the installed writer's allocation and retag body inside an enclosing frame. -/
theorem body_trace (table : OpenCall.Program) :
    Source.Steps (Entry.Allocation.Head table) 8 mainBody Sparse.empty (atF publicArg.toExpr) protectedState :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.EmptyMain.body_trace table

/-- Dispatch and execute an installed writer whose actual result is the public root. -/
theorem effect_trace {table : OpenCall.Program} (value : Int) (found : table "f" = some (callee value)) :
    Source.Steps (OpenCall.Head table) 4 (atF publicArg.toExpr) protectedState
      publicArg.toExpr (written value) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.EmptyMain.effect_trace value found

/-- The installed prologue represents the Reserved byte in both heap views. -/
theorem interpretation : TagView.Mixed.Interpretation protectedTags views views
    protectedState protectedState :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.EmptyMain.interpretation

/-- The prologue's call table records the physical ensuring-access protector. -/
theorem call_interpretation : CallResource.Interprets calls protectedState :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.EmptyMain.interprets

/-- Physical relation at the paired prologue before the writer is dispatched. -/
theorem state_related :
    StateRel Eq (heapletProjection protectedState.blocks.layout protectedTags views)
      (callProjection protectedState.blocks.layout calls) protectedState protectedState :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.EmptyMain.related

/-- Physical well-formedness after the protected writer's allocation and retag. -/
theorem prologue_wf : Source.StateWF protectedState :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.EmptyMain.prologue_wf

/-- The original Reserved write selects the checked tree effect. -/
theorem write_run :
    ProtectedWrite.write oldTree protectedState.calls ⟨address, writerTag, 1⟩ = some writtenTree :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.EmptyMain.write_run

/-- Every reachable running source slot from the installed empty main is reducible. -/
theorem source_safe : Concurrent.PoolSafe (Entry.Scheduled.Step (program 10)) start :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.EmptyMain.source_safe

/-- Every reachable running target slot from the installed empty main is reducible. -/
theorem target_safe : Concurrent.PoolSafe (Entry.Scheduled.Step (program 0)) start :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.EmptyMain.target_safe

variable {GF : BundledGFunctors.{0, 0, 0}} [CallResource.Resource GF]
  [TagView.Resource GF] [HeapView.Resource GF]

local bi (IProp GF)

/-- Install the protected writer with the existing authorities and the full call token. -/
theorem own_retag (names : Names) {table : CallResource.Table} {prior : CallResource.Payload}
    {c : CallId} {tags : TagView.Table} {tag : Sparse.NumericTag} {loc : Location}
    {mt ms : HeapView.Map} {vt vs : Sparse.Scalar} {t s : Sparse.State} {scalar : OpenCall.ScalarRel}
    (missingTag : get? tags tag = none)
    (missingT : get? mt (tag, loc.1) = none) (missingS : get? ms (tag, loc.1) = none)
    (callT : CallResource.Interprets (Iris.Std.insert table c (addEnsuringAccess prior tag loc)) t)
    (callS : CallResource.Interprets (Iris.Std.insert table c (addEnsuringAccess prior tag loc)) s)
    (interpret : TagView.Mixed.Interpretation (Iris.Std.insert tags tag .reserved)
      (TagView.Mixed.writeByte mt tag loc vt) (TagView.Mixed.writeByte ms tag loc vs) t s)
    (states : StateRel scalar
      (heapletProjection s.blocks.layout (Iris.Std.insert tags tag .reserved)
        (TagView.Mixed.writeByte mt tag loc vt))
      (callProjection s.blocks.layout (Iris.Std.insert table c (addEnsuringAccess prior tag loc))) t s) :
    ⊢ CallResource.Authority (GF := GF) names.calls table -∗ CallResource.Fragment names.calls c prior -∗
      TagView.Authority names.tags tags -∗ ghost_map_auth names.target (.own 1) mt -∗
      ghost_map_auth names.source (.own 1) ms ==∗
      World names scalar (Iris.Std.insert table c (addEnsuringAccess prior tag loc)) (Iris.Std.insert tags tag .reserved)
        (TagView.Mixed.writeByte mt tag loc vt) (TagView.Mixed.writeByte ms tag loc vs) t s ∗
      CallResource.Fragment names.calls c (addEnsuringAccess prior tag loc) ∗ Writer names .reserved loc tag vt vs :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.EmptyMain.own_retag names missingTag missingT missingS callT callS interpret states

/-- Reuse the actual empty-main prologue with the names of an existing empty world. -/
theorem entry_from_world (names : Names) :
    ⊢ World (GF := GF) names Eq ∅ ∅ ∅ ∅ Sparse.empty Sparse.empty ==∗
      ⌜Concurrent.PoolSteps (Entry.Scheduled.Step (program 0)) start (List.replicate 9 0) ready ∧
        Concurrent.PoolSteps (Entry.Scheduled.Step (program 10)) start (List.replicate 9 0) ready⌝ ∗
      Input (Activation.Step (program 10)) (writeWorld (GF := GF) names Eq calls)
        (writerResources names protector payload address writerTag) position ∗
      TagView.Fragment names.tags rootTag .publicTag :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.EmptyMain.entry_from_world names

/-- The actual paired empty-main prologues yield the Iris input of the installed call. -/
theorem entry_initializes :
    ⊢ |==> ∃ names : Names,
      ⌜Concurrent.PoolSteps (Entry.Scheduled.Step (program 0)) start (List.replicate 9 0) ready ∧
        Concurrent.PoolSteps (Entry.Scheduled.Step (program 10)) start (List.replicate 9 0) ready⌝ ∗
      Input (Activation.Step (program 10)) (writeWorld (GF := GF) names Eq calls)
        (writerResources names protector payload address writerTag) position ∗
      TagView.Fragment names.tags rootTag .publicTag :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.EmptyMain.entry_initializes (GF := GF)

/-- Match every finite returned target schedule from the installed empty main. -/
theorem match_return (GF : BundledGFunctors.{0, 0, 0}) [CallResource.Resource GF]
    [TagView.Resource GF] [HeapView.Resource GF] {schedule : List Nat} {last : Example18.Pool} {result : Source.Result}
    (run : Concurrent.PoolSteps (Entry.Scheduled.Step (program 0)) start schedule last)
    (returned : last.threads[0]? = some (.inr result)) :
    ∃ sourceEnd sourceResult, Replay (Entry.Scheduled.Step (program 10)) 0 start sourceEnd ∧
      sourceEnd.threads[0]? = some (.inr sourceResult) ∧ publicObservation result sourceResult ∧
      last.state.heap address = some (.integer 0) ∧ sourceEnd.state.heap address = some (.integer 10) ∧
      CallResource.ProtectedAt last.state protector writerTag address ∧
      CallResource.ProtectedAt sourceEnd.state protector writerTag address :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.EmptyMain.match_return GF run returned

/-- The concrete returned execution stores 0 and 10 and observes both live protectors. -/
theorem observed_run (GF : BundledGFunctors.{0, 0, 0}) [CallResource.Resource GF]
    [TagView.Resource GF] [HeapView.Resource GF] :
    Concurrent.PoolSteps (Entry.Scheduled.Step (program 0)) start (List.replicate 13 0) (stop 0) ∧
    ∃ sourceEnd, Replay (Entry.Scheduled.Step (program 10)) 0 start sourceEnd ∧
      (stop 0).threads[0]? = some (.inr publicArg) ∧ sourceEnd.threads[0]? = some (.inr publicArg) ∧
      (stop 0).state.heap address = some (.integer 0) ∧ sourceEnd.state.heap address = some (.integer 10) ∧
      CallResource.ProtectedAt (stop 0).state protector writerTag address ∧
      CallResource.ProtectedAt sourceEnd.state protector writerTag address :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.EmptyMain.observed_run GF

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.EmptyMain
