module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.External.Frame.Defs
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.External.Frame.Physical
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Thms

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.External.Frame

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Example18
open Example18.OpenCall (Program)
open Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded
open Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.External.Frame
open Iris Iris.BI ProofMode

variable {GF : BundledGFunctors} {Phase : Type}
variable {target source : Program} {kt ks : List Let}
variable {world localResources innerPost outerPost : Assertion GF Phase}

local bi (IProp GF)

private theorem input_unfilled {p : Position Phase} (resource : ResourceFrame kt ks world localResources)
    (canonical : Canonical p.source p.slot) :
    Input (Activation.Step source) world localResources (fillPosition kt ks p) ⊢
      Input (Activation.Step source) world localResources p := by
  iunfold Input
  iintro ⟨%valid, world, owned⟩
  ihave world := (resource.world p).mp $$ world
  ihave owned := (resource.localResources p).mp $$ owned
  iframe world owned
  ipureintro
  dsimp only [fillPosition, Position.after] at valid
  exact ⟨safe_unfilled canonical valid.1, by simpa only [lookup_here, Option.isSome_map] using valid.2.1,
    by simpa only [lookup_here, Option.isSome_map] using valid.2.2⟩

private theorem input_filled {p : Position Phase} (resource : ResourceFrame kt ks world localResources)
    (safe : Concurrent.PoolSafe (Activation.Step source) (fillPool ks p.slot p.source)) :
    Input (Activation.Step source) world localResources p ⊢
      Input (Activation.Step source) world localResources (fillPosition kt ks p) := by
  iunfold Input
  iintro ⟨%valid, world, owned⟩
  ihave world := (resource.world p).mpr $$ world
  ihave owned := (resource.localResources p).mpr $$ owned
  iframe world owned
  ipureintro
  dsimp only [fillPosition, Position.after]
  exact ⟨safe, by simpa only [lookup_here, Option.isSome_map] using valid.2.1,
    by simpa only [lookup_here, Option.isSome_map] using valid.2.2⟩

private theorem invert_progress {program : Program} {frames : List Let} {p known next : Example18.Pool}
    {i : Nat} (progress : Concurrent.PoolStep (Activation.Step program) p i known)
    (actual : Concurrent.PoolStep (Activation.Step program) (fillPool frames i p) i next) :
    ∃ out, Concurrent.PoolStep (Activation.Step program) p i out ∧ next = fillPool frames i out := by
  cases progress with
  | run atCode edge => exact invert_selected atCode (Callee.step_running edge) actual

theorem transport (resource : ResourceFrame kt ks world localResources)
    (observe : ∀ p, innerPost p ⊢ outerPost (fillPosition kt ks p)) :
    let inner := Sim (Activation.Step target) (Activation.Step source) world localResources innerPost;
    let outer := Sim (Activation.Step target) (Activation.Step source) world localResources outerPost;
    ⊢ (∀ p : Position Phase, ⌜Canonical p.source p.slot⌝ -∗ inner p -∗ outer (fillPosition kt ks p)) := by
  intro inner outer
  let inv : Assertion GF Phase := fun p => iprop(⌜Canonical p.source p.slot⌝ -∗
    body (Activation.Step target) (Activation.Step source) world localResources outerPost outer
      (fillPosition kt ks p))
  iloeb as IH
  iintro %p %canonical simulation
  iapply unfold_sim.mpr
  ihave least := unfold_sim.mp $$ simulation
  iapply (least_iter (rec := inner) (inv := inv)) $$ [] %p least %canonical
  imodintro
  iintro %q layer
  dsimp only [inv]
  iintro %canonical
  iapply unfold_least.mpr
  iintro input
  iunfold Input at input
  icases input with ⟨%valid, world, owned⟩
  ihave input : Input (Activation.Step source) world localResources (fillPosition kt ks q) $$ [world owned]
  · iunfold Input
    iframe world owned %valid
  · ihave input := input_unfilled resource canonical $$ input
    iunfold layer at layer
    imod layer $$ input with result
    iunfold LayerOutcome at result
    iunfold Outcome
    iunfold LayerOutcome
    icases result with (done | step)
    · imodintro
      ileft
      iunfold Finish at done
      icases done with ⟨%phase, %back, %replay, world, done⟩
      let endAt := q.after phase q.target back
      ihave world := (resource.world endAt).mpr $$ world
      ihave done := observe endAt $$ done
      iunfold Finish
      iexists phase, fillPool ks q.slot back
      dsimp only [fillPosition, Position.after, endAt] at *
      iframe world done
      ipureintro
      exact fill_replay replay
    · imodintro
      iright
      iunfold Select at step
      icases step with ⟨%progress, handle⟩
      obtain ⟨known, available⟩ := progress
      iunfold Select
      dsimp only [fillPosition, Position.after]
      isplitr [handle]
      · ipureintro
        exact ⟨_, fill_step available⟩
      · iintro %actualNext %actual
        obtain ⟨next, innerStep, rfl⟩ := invert_progress available actual
        imod handle $$ %next %innerStep with branch
        imodintro
        icases branch with (stutter | matched)
        · ileft
          iunfold TargetOnly at stutter
          icases stutter with ⟨%phase, input, go⟩
          have safe : Concurrent.PoolSafe (Activation.Step source) (fillPool ks q.slot q.source) := valid.1
          ihave input := input_filled (p := q.after phase next q.source) resource safe $$ input
          iunfold TargetOnly
          iexists phase
          dsimp only [inv, fillPosition, Position.after] at *
          iframe input
          iapply go $$ %canonical
        · iright
          iunfold Matched at matched
          icases matched with ⟨%phase, %ready, %back, %physical, delayed⟩
          obtain ⟨replay, positive⟩ := physical
          have replay' := fill_replay (frames := ks) replay
          have positive' := fill_step (frames := ks) (i := q.slot) positive
          have safe : Concurrent.PoolSafe (Activation.Step source) (fillPool ks q.slot back) :=
            replay_safe (replay_single positive') (replay_safe replay' valid.1)
          have canonical' := canonical_step (canonical_steps canonical replay.choose_spec) positive
          iunfold Matched
          iexists phase, fillPool ks q.slot ready, fillPool ks q.slot back
          isplitr [delayed]
          · ipureintro
            exact ⟨replay', positive'⟩
          · inext
            icases delayed with ⟨input, continuation⟩
            ihave input := input_filled (p := q.after phase next back) resource safe $$ input
            dsimp only [fillPosition, Position.after] at *
            iframe input
            iapply IH $$ %(Position.mk phase q.slot next back) %canonical' continuation

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.External.Frame
