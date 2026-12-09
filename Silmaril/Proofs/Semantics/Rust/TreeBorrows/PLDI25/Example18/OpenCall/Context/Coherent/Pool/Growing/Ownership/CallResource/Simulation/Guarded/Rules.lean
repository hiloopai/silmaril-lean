module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.Defs
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.Replay

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Example18
open Example18.OpenCall (Program seq)
open Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership
open Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded
open Iris Iris.OFE Iris.BI ProofMode

variable {GF : BundledGFunctors} {Phase : Type}
variable {targetStep sourceStep : Step} {world localResources post : Assertion GF Phase}
variable {p : Position Phase}

local bi (IProp GF)

theorem unfold_sim :
    Sim targetStep sourceStep world localResources post p ⊣⊢
      body targetStep sourceStep world localResources post
        (Sim targetStep sourceStep world localResources post) p := by
  exact BI.equiv_iff.1 <| OFE.eq_dist_2 fun _ =>
    (fixpoint_unfold (body targetStep sourceStep world localResources post).toContractiveHom).dist p

theorem unfold_least {rec : Assertion GF Phase} :
    body targetStep sourceStep world localResources post rec p ⊣⊢
      (Input sourceStep world localResources p -∗ |==>
        Outcome targetStep sourceStep world localResources post rec p) := by
  exact (least_fixpoint_unfold (layer targetStep sourceStep world localResources post rec)).to_bi

theorem least_iter {rec inv : Assertion GF Phase} :
    ⊢ □ (∀ q, layer targetStep sourceStep world localResources post rec inv q -∗ inv q) -∗
      ∀ q, body targetStep sourceStep world localResources post rec q -∗ inv q := by
  letI : NonExpansive inv := ⟨fun _ _ _ h => by cases (show _ = _ from h); exact .rfl⟩
  exact least_fixpoint_iter (layer targetStep sourceStep world localResources post rec)

theorem select_actual {handle : Example18.Pool → IProp GF} {next : Example18.Pool}
    (actual : Concurrent.PoolStep targetStep p.target p.slot next) :
    ⊢ Select targetStep p handle ==∗ handle next := by
  iunfold Select
  iintro ⟨_, steps⟩
  iapply steps $$ %next %actual

theorem open_least {rec : Assertion GF Phase} :
    ⊢ body targetStep sourceStep world localResources post rec p ∗
        Input sourceStep world localResources p ==∗
      Outcome targetStep sourceStep world localResources post rec p := by
  iintro ⟨least, input⟩
  ihave opened := unfold_least.mp $$ least
  iapply opened $$ input

theorem least_stuck_post {rec : Assertion GF Phase}
    (stuck : ∀ next, ¬ Concurrent.PoolStep targetStep p.target p.slot next) :
    ⊢ body targetStep sourceStep world localResources post rec p ∗
        Input sourceStep world localResources p ==∗ Finish sourceStep world post p := by
  iintro start
  imod open_least $$ start with outcome
  iunfold Outcome at outcome
  iunfold LayerOutcome at outcome
  icases outcome with (done | step)
  · imodintro
    iexact done
  · iunfold Select at step
    icases step with ⟨%ready, _⟩
    obtain ⟨next, actual⟩ := ready
    exact False.elim (stuck next actual)

private theorem select_mono {first rest : Example18.Pool → IProp GF}
    (weaken : ∀ next, first next ⊢ rest next) :
    Select targetStep p first ⊢ Select targetStep p rest := by
  iunfold Select
  iintro ⟨ready, handle⟩
  iframe ready
  iintro %next %actual
  imod handle $$ %next %actual with branch
  imodintro
  iapply weaken next $$ branch

theorem least_target {rec : Assertion GF Phase} :
    ⊢ (Input sourceStep world localResources p -∗ |==>
        Select targetStep p (TargetOnly sourceStep world localResources
          (body targetStep sourceStep world localResources post rec) p)) -∗
      body targetStep sourceStep world localResources post rec p := by
  iintro step
  iapply unfold_least.mpr
  iintro input
  imod step $$ input with next
  imodintro
  iunfold Outcome
  iunfold LayerOutcome
  iright
  iapply select_mono (fun _ => or_intro_l) $$ next

theorem least_finish {rec : Assertion GF Phase} :
    ⊢ (Input sourceStep world localResources p -∗ |==> Finish sourceStep world post p) -∗
      body targetStep sourceStep world localResources post rec p := by
  iintro finish
  iapply unfold_least.mpr
  iintro input
  imod finish $$ input with result
  imodintro
  iunfold Outcome
  iunfold LayerOutcome
  ileft
  iexact result

theorem least_zero {rec : Assertion GF Phase} :
    ⊢ (Input sourceStep world localResources p -∗ |==> (world p ∗ post p)) -∗
      body targetStep sourceStep world localResources post rec p := by
  iintro finish
  iapply least_finish
  iintro input
  imod finish $$ input with ⟨world, post⟩
  imodintro
  iunfold Finish
  iexists p.phase, p.source
  dsimp only [Position.after]
  iframe world post
  ipureintro
  exact replay_refl

theorem replay_input {phase : Phase} {ready : Example18.Pool}
    (replay : Replay sourceStep p.slot p.source ready)
    (restore : (world p ∗ localResources p) ⊢ |==>
      (world (p.after phase p.target ready) ∗ localResources (p.after phase p.target ready))) :
    ⊢ Input sourceStep world localResources p ==∗
      Input sourceStep world localResources (p.after phase p.target ready) := by
  iunfold Input
  iintro ⟨%valid, world, resources⟩
  imod restore $$ [$world $resources] with ⟨world, resources⟩
  imodintro
  iframe world resources
  ipureintro
  exact ⟨replay_safe replay valid.1, valid.2.1, replay_present replay valid.2.2⟩

theorem least_finish_after {rec : Assertion GF Phase} {phase : Phase} {ready : Example18.Pool}
    (replay : Replay sourceStep p.slot p.source ready)
    (restore : (world p ∗ localResources p) ⊢ |==>
      (world (p.after phase p.target ready) ∗ localResources (p.after phase p.target ready))) :
    ⊢ (Input sourceStep world localResources (p.after phase p.target ready) -∗ |==>
        (world (p.after phase p.target ready) ∗ post (p.after phase p.target ready))) -∗
      body targetStep sourceStep world localResources post rec p := by
  iintro post
  iapply least_finish
  iintro input
  imod replay_input replay restore $$ input with after
  imod post $$ after with ⟨world, done⟩
  imodintro
  iunfold Finish
  iexists phase, ready
  iframe world done %replay

theorem intro_finish :
    ⊢ (Input sourceStep world localResources p -∗ |==> Finish sourceStep world post p) -∗
      Sim targetStep sourceStep world localResources post p := by
  iintro finish
  iapply unfold_sim.mpr
  iapply least_finish $$ finish

theorem intro_step :
    ⊢ (Input sourceStep world localResources p -∗ |==>
        Advance targetStep sourceStep world localResources
          (Sim targetStep sourceStep world localResources post) p) -∗
      Sim targetStep sourceStep world localResources post p := by
  iintro step
  iapply unfold_sim.mpr
  iapply unfold_least.mpr
  iintro input
  imod step $$ input with next
  imodintro
  iunfold Outcome
  iunfold LayerOutcome
  iright
  iunfold Advance at next
  iapply select_mono (fun _ => or_intro_r) $$ next

theorem intro_post :
    ⊢ (Input sourceStep world localResources p -∗ |==> (world p ∗ post p)) -∗
      Sim targetStep sourceStep world localResources post p := by
  iintro finish
  iapply unfold_sim.mpr
  iapply least_zero $$ finish

theorem resume :
    ▷ (Input sourceStep world localResources p ∗ Sim targetStep sourceStep world localResources post p) ⊢
      ▷ |==> Outcome targetStep sourceStep world localResources post
        (Sim targetStep sourceStep world localResources post) p := by
  apply later_mono
  iintro ⟨input, sim⟩
  ihave least := unfold_sim.mp $$ sim
  ihave opened := unfold_least.mp $$ least
  iapply opened $$ input

theorem target_resume {rec : Assertion GF Phase} {next : Example18.Pool} :
    ⊢ TargetOnly sourceStep world localResources
        (body targetStep sourceStep world localResources post rec) p next ==∗
      ∃ phase : Phase, Outcome targetStep sourceStep world localResources post rec
        (p.after phase next p.source) := by
  iintro targetOnly
  iunfold TargetOnly at targetOnly
  icases targetOnly with ⟨%phase, input, least⟩
  imod open_least $$ [$least $input] with outcome
  imodintro
  iexists phase
  iexact outcome

theorem advance_resume {next : Example18.Pool}
    (targetPhysical : Concurrent.PoolStep targetStep p.target p.slot next) :
    ⊢ Advance targetStep sourceStep world localResources
        (Sim targetStep sourceStep world localResources post) p ==∗
      ∃ phase : Phase, ∃ ready : Example18.Pool, ∃ back : Example18.Pool,
        ⌜Replay sourceStep p.slot p.source ready ∧
          Concurrent.PoolStep sourceStep ready p.slot back ∧
          (∃ n : Nat, Concurrent.PoolSteps sourceStep p.source (List.replicate (n + 1) p.slot) back)⌝ ∗
        ▷ |==> Outcome targetStep sourceStep world localResources post
          (Sim targetStep sourceStep world localResources post) (p.after phase next back) := by
  iintro advance
  iunfold Advance at advance
  imod select_actual targetPhysical $$ advance with paired
  iunfold Matched at paired
  icases paired with ⟨%phase, %ready, %back, %sourcePhysical, delayed⟩
  ihave continuation := resume $$ delayed
  imodintro
  iexists phase, ready, back
  iframe continuation
  ipureintro
  exact ⟨sourcePhysical.1, sourcePhysical.2, replay_then_step sourcePhysical.1 sourcePhysical.2⟩

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded
