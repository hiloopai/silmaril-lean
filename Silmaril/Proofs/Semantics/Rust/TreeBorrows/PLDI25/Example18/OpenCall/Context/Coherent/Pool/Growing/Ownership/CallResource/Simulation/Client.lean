module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Thms

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Client

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Example18
open Example18.OpenCall (Program ScalarRel seq)
open Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership
open Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource (Ensures Payload)
open Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation
open TagView.Mixed (activateKind writeByte PrivateSeparated)
open Iris Iris.BI ProofMode

variable {GF : BundledGFunctors} [CallResource.Resource GF] [TagView.Resource GF] [HeapView.Resource GF]

local bi (IProp GF)

/-- Feed an actual target selection into the Iris rule, then execute each
anonymous let using the exact slot lookup that the rule returns. The world
and full fragments are available at these new physical continuations. -/
theorem write_then_resume {names : Names} {scalar : ScalarRel} {table : CallResource.Table}
    {call : CallId} {payload : Payload} {tags : TagView.Table} {mt ms : HeapView.Map}
    {loc : Location} {tag : Sparse.NumericTag} {targetOld sourceOld : Sparse.Scalar}
    {targetProgram sourceProgram : Program} {targetValue sourceValue : Int}
    {targetTail sourceTail : Source.Expr} {t s initial mid : Example18.Pool}
    {schedule : List Nat} {i : Nat}
    (safe : Concurrent.PoolSafe (Activation.Step sourceProgram) initial)
    (reached : Concurrent.PoolSteps (Activation.Step sourceProgram) initial schedule s)
    (targetAt : t.threads[i]? =
      some (.inl (seq (.write (.place ⟨loc, tag, 1⟩) (.val [.integer targetValue])) targetTail)))
    (sourceAt : s.threads[i]? =
      some (.inl (seq (.write (.place ⟨loc, tag, 1⟩) (.val [.integer sourceValue])) sourceTail)))
    (actual : Concurrent.PoolStep (Activation.Step targetProgram) t i mid)
    (ensures : Ensures payload tag loc)
    (separateT : PrivateSeparated tags mt tag loc.1) (separateS : PrivateSeparated tags ms tag loc.1)
    (frame : IProp GF) :
    ⊢ World names scalar table tags mt ms t.state s.state ∗ CallResource.Fragment names.calls call payload ∗
        Writer names .reserved loc tag targetOld sourceOld ∗ frame ==∗
      ∃ targetNext sourceNext : Example18.Pool,
        ⌜Concurrent.PoolStep (Activation.Step targetProgram) mid i targetNext ∧
          Concurrent.PoolSteps (Activation.Step sourceProgram) s [i, i] sourceNext ∧
          targetNext.threads[i]? = some (asThread targetTail) ∧
          sourceNext.threads[i]? = some (asThread sourceTail)⌝ ∗
        World names scalar table (activateKind tags tag)
          (writeByte mt tag loc (.integer targetValue)) (writeByte ms tag loc (.integer sourceValue))
          targetNext.state sourceNext.state ∗ CallResource.Fragment names.calls call payload ∗
        Writer names .active loc tag (.integer targetValue) (.integer sourceValue) ∗ frame := by
  iintro before
  imod selected_write (targetProgram := targetProgram) safe reached targetAt sourceAt ensures separateT separateS
    frame $$ before with ⟨_, step⟩
  imod step $$ %mid %actual with ⟨%back, %matched, world, owned, writer, frame⟩
  obtain ⟨targetBind, targetLookup⟩ := discard_poison (program := targetProgram) matched.2.1
  obtain ⟨sourceBind, sourceLookup⟩ := discard_poison (program := sourceProgram) matched.2.2.1
  imodintro
  iexists mid.replace i (asThread targetTail) mid.state, back.replace i (asThread sourceTail) back.state
  dsimp only [Concurrent.Pool.replace]
  iframe world owned writer frame
  ipureintro
  exact ⟨targetBind, .cons matched.1 (.cons sourceBind .refl), targetLookup, sourceLookup⟩

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Client
