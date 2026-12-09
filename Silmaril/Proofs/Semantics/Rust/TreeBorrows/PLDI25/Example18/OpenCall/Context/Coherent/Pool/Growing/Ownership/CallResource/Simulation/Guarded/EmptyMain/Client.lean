module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.EmptyMain.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.External.Installed.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.Adequacy.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.Thms
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.EmptyMain.Physical
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.EmptyMain.Resources
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Thms

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.EmptyMain

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Example18
open Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership
open Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation (Names World init_empty)
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.EmptyMain
open Iris Iris.BI

variable {GF : BundledGFunctors.{0, 0, 0}} [CallResource.Resource GF]
  [TagView.Resource GF] [HeapView.Resource GF]

local bi (IProp GF)

/-- Reuse the actual empty-main prologue with the names of an existing empty world. -/
theorem entry_from_world (names : Names) :
    ⊢ World (GF := GF) names Eq ∅ ∅ ∅ ∅ Sparse.empty Sparse.empty ==∗
      ⌜Concurrent.PoolSteps (Entry.Scheduled.Step (program 0)) start (List.replicate 9 0) ready ∧
        Concurrent.PoolSteps (Entry.Scheduled.Step (program 10)) start (List.replicate 9 0) ready⌝ ∗
      Input (Activation.Step (program 10)) (writeWorld (GF := GF) names Eq calls)
        (writerResources names protector payload address writerTag) position ∗
      TagView.Fragment names.tags rootTag .publicTag := by
  iintro world
  imod (initialize_from_empty names (suffix_safe 10)) $$ world with ⟨input, root⟩
  imodintro
  iframe input root
  exact pure_intro ⟨reach_ready 0, reach_ready 10⟩

theorem entry_initializes :
    ⊢ |==> ∃ names : Names,
      ⌜Concurrent.PoolSteps (Entry.Scheduled.Step (program 0)) start (List.replicate 9 0) ready ∧
        Concurrent.PoolSteps (Entry.Scheduled.Step (program 10)) start (List.replicate 9 0) ready⌝ ∗
      Input (Activation.Step (program 10)) (writeWorld (GF := GF) names Eq calls)
        (writerResources names protector payload address writerTag) position ∗
      TagView.Fragment names.tags rootTag .publicTag := by
  imod (init_empty (GF := GF) Eq) with ⟨%names, world⟩
  imod (entry_from_world names) $$ world with ready
  imodintro
  iexists names
  iexact ready

theorem source_safe : Concurrent.PoolSafe (Entry.Scheduled.Step (program 10)) start :=
  Entry.Scheduled.prefix_safe (entry_prefix 10) (Entry.Scheduled.lift_safe (suffix_safe 10))

theorem target_safe : Concurrent.PoolSafe (Entry.Scheduled.Step (program 0)) start :=
  Entry.Scheduled.prefix_safe (entry_prefix 0) (Entry.Scheduled.lift_safe (suffix_safe 0))

private theorem entry_to_stop (value : Int) :
    Concurrent.PoolSteps (Entry.Scheduled.Step (program value)) start (List.replicate 13 0) (stop value) := by
  have last := Entry.Scheduled.lift_run (suffix_run value)
  exact append (reach_ready value) last
where
  append {step : OpenCall.LeafStep} {a b c : Example18.Pool} {is js : List Nat}
      (first : Concurrent.PoolSteps step a is b) (next : Concurrent.PoolSteps step b js c) :
      Concurrent.PoolSteps step a (is ++ js) c := by
    induction first with
    | refl => exact next
    | cons head _ ih => exact .cons head (ih next)

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.External (identitySite publicObservation)

theorem match_return (GF : BundledGFunctors.{0, 0, 0}) [CallResource.Resource GF]
    [TagView.Resource GF] [HeapView.Resource GF] {schedule : List Nat} {last : Example18.Pool} {result : Source.Result}
    (run : Concurrent.PoolSteps (Entry.Scheduled.Step (program 0)) start schedule last)
    (returned : last.threads[0]? = some (.inr result)) :
    ∃ sourceEnd sourceResult, Replay (Entry.Scheduled.Step (program 10)) 0 start sourceEnd ∧
      sourceEnd.threads[0]? = some (.inr sourceResult) ∧ publicObservation result sourceResult ∧
      last.state.heap address = some (.integer 0) ∧ sourceEnd.state.heap address = some (.integer 10) ∧
      CallResource.ProtectedAt last.state protector writerTag address ∧
      CallResource.ProtectedAt sourceEnd.state protector writerTag address := by
  obtain ⟨rest, _, suffix⟩ := Entry.Scheduled.prefix_return (entry_prefix 0) run returned
  have actual := (Entry.Scheduled.restrict_run (suffix_safe 0) suffix).1
  have scheduleShape := (Adequacy.singleton_schedule (by rfl : ready.threads.length = 1) actual).2
  have repeated : Concurrent.PoolSteps (Activation.Step (program 0)) position.target
      (List.replicate rest.length position.slot) last := scheduleShape ▸ actual
  have atCall : (identitySite "f").callAt position publicArg publicArg := ⟨rfl, rfl⟩
  have initial : ⊢ |==> ∃ names : Names,
      Input (Activation.Step (program 10)) (writeWorld (GF := GF) names Eq calls)
        (writerResources names protector payload address writerTag) position ∗
      TagView.Fragment names.tags rootTag .publicTag := by
    imod (entry_initializes (GF := GF)) with ⟨%names, _, input, root⟩
    imodintro
    iexists names
    iframe input root
  obtain ⟨sourceEnd, sourceResult, matched, sourceReturn, agrees, targetLive, sourceLive⟩ :=
    External.protected_f_finite_return (scalar := Eq) (calls := calls) (call := protector)
      (loc := address) (tag := writerTag) (payload := payload) (xt := "arg") (xs := "arg")
      ensures separate separate rfl rfl rfl atCall repeated returned initial
  obtain ⟨n, sourceTail⟩ := matched
  have whole : Replay (Entry.Scheduled.Step (program 10)) 0 start sourceEnd :=
    replay_trans ⟨9, reach_ready 10⟩ ⟨n, Entry.Scheduled.lift_run sourceTail⟩
  have targetEnd := suffix_return 0 actual returned
  have sourceFinal := suffix_return 10 sourceTail sourceReturn
  exact ⟨sourceEnd, sourceResult, whole, sourceReturn, agrees,
    targetEnd.symm ▸ stored_value 0, sourceFinal.symm ▸ stored_value 10, targetLive, sourceLive⟩

theorem observed_run (GF : BundledGFunctors.{0, 0, 0}) [CallResource.Resource GF]
    [TagView.Resource GF] [HeapView.Resource GF] :
    Concurrent.PoolSteps (Entry.Scheduled.Step (program 0)) start (List.replicate 13 0) (stop 0) ∧
    ∃ sourceEnd, Replay (Entry.Scheduled.Step (program 10)) 0 start sourceEnd ∧
      (stop 0).threads[0]? = some (.inr publicArg) ∧ sourceEnd.threads[0]? = some (.inr publicArg) ∧
      (stop 0).state.heap address = some (.integer 0) ∧ sourceEnd.state.heap address = some (.integer 10) ∧
      CallResource.ProtectedAt (stop 0).state protector writerTag address ∧
      CallResource.ProtectedAt sourceEnd.state protector writerTag address := by
  have target := entry_to_stop 0
  obtain ⟨sourceEnd, result, source, finished, _, targetByte, sourceByte, targetLive, sourceLive⟩ :=
    match_return GF target (by rfl)
  obtain ⟨count, sourceRun⟩ := source
  obtain ⟨_, _, activation⟩ := Entry.Scheduled.prefix_return (entry_prefix 10) sourceRun finished
  have endpoint := suffix_return 10 ((Entry.Scheduled.restrict_run (suffix_safe 10) activation).1) finished
  have same : result = publicArg := by
    have atResult : sourceEnd.threads[0]? = some (.inr publicArg) := endpoint.symm ▸ rfl
    exact Sum.inr.inj (Option.some.inj (finished.symm.trans atResult))
  subst result
  exact ⟨target, sourceEnd, ⟨count, sourceRun⟩, rfl, finished, targetByte, sourceByte, targetLive, sourceLive⟩

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.EmptyMain
