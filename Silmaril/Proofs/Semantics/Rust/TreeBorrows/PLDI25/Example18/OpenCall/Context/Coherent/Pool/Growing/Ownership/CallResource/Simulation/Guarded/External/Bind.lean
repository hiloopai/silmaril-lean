module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.External.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.Thms

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.External

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Example18
open Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded
open Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.External
open Iris Iris.BI ProofMode

variable {GF : BundledGFunctors} {Phase : Type}
variable {targetStep sourceStep : Step} {world localResources bodyPost post : Assertion GF Phase}

local bi (IProp GF)

theorem resume_replayed {p : Position Phase} {phase : Phase} {ready : Example18.Pool}
    (replay : Replay sourceStep p.slot p.source ready) :
    let sim := Sim targetStep sourceStep world localResources post;
    let current := p.after phase p.target ready;
    ⊢ Input sourceStep world localResources current ∗ sim current ==∗
      Outcome targetStep sourceStep world localResources post sim p := by
  intro sim current
  iintro ⟨input, after⟩
  ihave least := unfold_sim.mp $$ after
  imod open_least $$ [$least $input] with outcome
  iunfold Outcome at outcome
  iunfold Outcome
  iunfold LayerOutcome at outcome
  iunfold LayerOutcome
  imodintro
  icases outcome with (done | step)
  · ileft
    iunfold Finish at done
    iunfold Finish
    icases done with ⟨%phase', %back, %rest, world, post⟩
    iexists phase', back
    dsimp only [current, Position.after] at *
    have combined := replay_trans replay rest
    iframe world post %combined
  · iright
    iunfold Select at step
    iunfold Select
    icases step with ⟨canStep, handle⟩
    dsimp only [current, Position.after] at *
    iframe canStep
    iintro %next %actual
    imod handle $$ %next %actual with branch
    imodintro
    icases branch with (stutter | paired)
    · iunfold TargetOnly at stutter
      icases stutter with ⟨%phase', input, least⟩
      rcases replay_last replay with rfl | ⟨before, prefixRun, positive⟩
      · ileft
        iunfold TargetOnly
        iexists phase'
        dsimp only [Position.after] at *
        iframe input least
      · iright
        iunfold Matched
        iexists phase', before, ready
        dsimp only [Position.after] at *
        isplitr [input least]
        · ipureintro
          exact ⟨prefixRun, positive⟩
        · inext
          iframe input
          iapply unfold_sim.mpr $$ least
    · iright
      iunfold Matched at paired
      iunfold Matched
      icases paired with ⟨%phase', %mid, %back, %physical, delayed⟩
      iexists phase', mid, back
      dsimp only [Position.after] at *
      iframe delayed
      ipureintro
      exact ⟨replay_trans replay physical.1, physical.2⟩

theorem bind_post :
    let outer := Sim targetStep sourceStep world localResources post;
    let inner := Sim targetStep sourceStep world localResources bodyPost;
    ⊢ (∀ p : Position Phase, inner p -∗
      (∀ q : Position Phase, bodyPost q -∗ localResources q ∗ outer q) -∗ outer p) := by
  intro outer inner
  let consumer : IProp GF := iprop(∀ q : Position Phase, bodyPost q -∗ localResources q ∗ outer q)
  let inv : Assertion GF Phase :=
    fun q => iprop(consumer -∗ body targetStep sourceStep world localResources post outer q)
  iloeb as IH
  iintro %p inner continuation
  iapply unfold_sim.mpr
  ihave least := unfold_sim.mp $$ inner
  iapply (least_iter (rec := inner) (inv := inv)) $$ [] %p least continuation
  imodintro
  iintro %q layer
  dsimp only [inv]
  iintro continuation
  iapply unfold_least.mpr
  iintro input
  iunfold Input at input
  icases input with ⟨%valid, world, resources⟩
  iunfold layer at layer
  ihave initial : Input sourceStep world localResources q $$ [world resources]
  · iunfold Input
    iframe world resources %valid
  · imod layer $$ initial with result
    iunfold LayerOutcome at result
    icases result with (done | step)
    · iunfold Finish at done
      icases done with ⟨%phase, %ready, %replay, world, result⟩
      let current := q.after phase q.target ready
      iunfold consumer at continuation
      ihave ⟨resources, after⟩ := continuation $$ %current result
      ihave input : Input sourceStep world localResources current $$ [world resources]
      · iunfold Input
        iframe world resources
        ipureintro
        exact ⟨replay_safe replay valid.1, valid.2.1, replay_present replay valid.2.2⟩
      · iapply resume_replayed replay $$ [$input $after]
    · imodintro
      iunfold Outcome
      iunfold LayerOutcome
      iright
      iunfold Select at step
      iunfold Select
      icases step with ⟨ready, handle⟩
      iframe ready
      iintro %next %actual
      imod handle $$ %next %actual with branch
      imodintro
      icases branch with (stutter | paired)
      · ileft
        iunfold TargetOnly at stutter
        iunfold TargetOnly
        icases stutter with ⟨%phase, input, go⟩
        iexists phase
        iframe input
        dsimp only [inv] at *
        iapply go $$ continuation
      · iright
        iunfold Matched at paired
        iunfold Matched
        icases paired with ⟨%phase, %ready, %back, %physical, delayed⟩
        iexists phase, ready, back
        iframe %physical
        inext
        icases delayed with ⟨input, inner⟩
        iframe input
        iapply IH $$ %(q.after phase next back) inner continuation

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.External
