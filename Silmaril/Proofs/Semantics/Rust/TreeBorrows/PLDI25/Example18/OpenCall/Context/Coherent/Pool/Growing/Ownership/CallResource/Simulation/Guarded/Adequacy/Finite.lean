module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.Adequacy.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.Thms

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.Adequacy

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Example18
open Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded
open Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.Adequacy
open Iris Iris.BI ProofMode

variable {GF : BundledGFunctors} {Phase : Type}
variable {targetStep sourceStep : Step} {world localResources post : Assertion GF Phase}
variable {observe : Observation}

local bi (IProp GF)

private theorem budget_intro {P : IProp GF} (n : Nat) : P ⊢ Budget n P := by
  induction n with
  | zero => exact bupd_intro
  | succ n ih => exact ih.trans (later_intro.trans bupd_intro)

private theorem budget_step {P : IProp GF} (n : Nat) : ▷ Budget n P ⊢ Budget (n + 1) P :=
  bupd_intro

private theorem budget_join {P : IProp GF} (n : Nat) : (|==> Budget n P) ⊢ Budget n P := by
  cases n <;> exact bupd_trans

private theorem budget_mono {P Q : IProp GF} (entails : P ⊢ Q) (n : Nat) :
    Budget n P ⊢ Budget n Q := by
  induction n with
  | zero => exact bupd_mono entails
  | succ n ih => exact bupd_mono (later_mono ih)

private theorem prepend {slot : Nat} {s mid last : Example18.Pool}
    (prefixRun : Replay sourceStep slot s mid) :
    FiniteOutcome targetStep sourceStep observe slot mid last →
      FiniteOutcome targetStep sourceStep observe slot s last := by
  rintro ⟨stop, suffix, outcome⟩
  exact ⟨stop, replay_trans prefixRun suffix, outcome⟩

theorem extract (terminal : Terminal targetStep observe)
    (projection : ∀ p, post p ⊢ ⌜observe p.slot p.target p.source⌝) (budget : Nat) :
    ⊢ (∀ p : Position Phase, Sim targetStep sourceStep world localResources post p -∗
      ∀ n : Nat, ∀ last : Example18.Pool,
      ⌜n ≤ budget ∧ Concurrent.PoolSteps targetStep p.target (List.replicate n p.slot) last⌝ -∗
      Input sourceStep world localResources p -∗
      Budget budget (iprop(⌜FiniteOutcome targetStep sourceStep observe p.slot p.source last⌝))) := by
  let sim := Sim targetStep sourceStep world localResources post
  induction budget using Nat.strongRecOn with
  | ind budget smaller =>
    let inv : Assertion GF Phase := fun p => iprop(∀ n : Nat, ∀ last : Example18.Pool,
      ⌜n ≤ budget ∧ Concurrent.PoolSteps targetStep p.target (List.replicate n p.slot) last⌝ -∗
      Input sourceStep world localResources p -∗
      Budget budget (iprop(⌜FiniteOutcome targetStep sourceStep observe p.slot p.source last⌝)))
    iintro %p simulation
    ihave least := unfold_sim.mp $$ simulation
    iapply (least_iter (rec := sim) (inv := inv)) $$ [] %p least
    imodintro
    iintro %q layer
    dsimp only [inv]
    iintro %n %last %run input
    obtain ⟨within, actual⟩ := run
    iapply budget_join budget
    iunfold layer at layer
    imod layer $$ input with result
    iunfold LayerOutcome at result
    cases n with
    | zero =>
      cases actual
      imodintro
      iapply budget_intro budget
      icases result with (done | progress)
      · iunfold Finish at done
        icases done with ⟨%phase, %back, %replay, _, post⟩
        ihave %seen := projection (q.after phase q.target back) $$ post
        ipureintro
        exact ⟨back, replay, .inr seen⟩
      · iunfold Select at progress
        icases progress with ⟨%ready, _⟩
        ipureintro
        exact ⟨q.source, replay_refl, .inl ready⟩
    | succ n =>
      cases actual with
      | @cons _ next _ _ _ edge tail =>
        icases result with (done | progress)
        · iunfold Finish at done
          icases done with ⟨%phase, %back, _, _, post⟩
          ihave %seen := projection (q.after phase q.target back) $$ post
          exact False.elim (terminal seen edge)
        · imod select_actual edge $$ progress with choice
          imodintro
          icases choice with (stutter | matched)
          · iunfold TargetOnly at stutter
            icases stutter with ⟨%phase, input, go⟩
            have shorter : n ≤ budget := Nat.le_trans (Nat.le_succ n) within
            have allowed : n ≤ budget ∧ Concurrent.PoolSteps targetStep
                (q.after phase next q.source).target (List.replicate n (q.after phase next q.source).slot) last :=
              ⟨shorter, tail⟩
            dsimp only [inv, Position.after] at *
            iapply go $$ %n %last %allowed input
          · cases budget with
            | zero => exact False.elim (Nat.not_succ_le_zero n within)
            | succ budget =>
              iunfold Matched at matched
              icases matched with ⟨%phase, %mid, %back, %physical, delayed⟩
              have prefixRun := replay_trans physical.1 (replay_single physical.2)
              let after := q.after phase next back
              have rest : n ≤ budget ∧ Concurrent.PoolSteps targetStep after.target (List.replicate n after.slot) last :=
                ⟨Nat.le_of_succ_le_succ within, tail⟩
              iapply budget_step budget
              inext
              icases delayed with ⟨input, sim⟩
              iapply (budget_mono (pure_mono (prepend (targetStep := targetStep) (observe := observe) (last := last) prefixRun)) budget) $$ [input sim]
              ihave tailOutcome := smaller budget (Nat.lt_succ_self budget) $$ %after sim %n %last %rest input
              dsimp only [after, Position.after] at *
              iexact tailOutcome

theorem finite_allocated {Model : Type} {world localResources post : Model → Assertion GF Phase}
    {p : Position Phase} {n : Nat} {last : Example18.Pool}
    (terminal : Terminal targetStep observe)
    (projection : ∀ m p, post m p ⊢ ⌜observe p.slot p.target p.source⌝)
    (run : Concurrent.PoolSteps targetStep p.target (List.replicate n p.slot) last)
    (init : ⊢ |==> ∃ m : Model,
      Input sourceStep (world m) (localResources m) p ∗ Sim targetStep sourceStep (world m) (localResources m) (post m) p) :
    FiniteOutcome targetStep sourceStep observe p.slot p.source last := by
  apply (UPred.pure_soundness (M := IResUR GF))
  apply UPred.modal_soundness (.bupd :: modalities n)
  change iprop(⊢ |==> Budget n (iprop(⌜FiniteOutcome targetStep sourceStep observe p.slot p.source last⌝)))
  ihave initial := init
  imod initial with ⟨%model, input, sim⟩
  imodintro
  have actual := And.intro (Nat.le_refl n) run
  iapply (extract terminal (projection model) n) $$ %p sim %n %last %actual input

theorem finite_initialized {p : Position Phase} {n : Nat} {last : Example18.Pool}
    (terminal : Terminal targetStep observe)
    (projection : ∀ p, post p ⊢ ⌜observe p.slot p.target p.source⌝)
    (run : Concurrent.PoolSteps targetStep p.target (List.replicate n p.slot) last)
    (init : ⊢ |==> (Input sourceStep world localResources p ∗ Sim targetStep sourceStep world localResources post p)) :
    FiniteOutcome targetStep sourceStep observe p.slot p.source last := by
  apply finite_allocated (Model := Unit) (world := fun _ => world) (localResources := fun _ => localResources)
    (post := fun _ => post) (observe := observe) terminal (fun _ => projection) run
  ihave initial := init
  imod initial with ⟨input, sim⟩
  imodintro
  iexists ()
  iframe input sim

theorem returned_stuck {step : Step} {p next : Example18.Pool} {i : Nat} {value : Source.Result}
    (returned : p.threads[i]? = some (.inr value)) :
    ¬ Concurrent.PoolStep step p i next := by
  intro actual
  cases actual with
  | run found _ => cases returned.symm.trans found

theorem returns_terminal (step : Step) (related : OpenCall.ResultRel) : Terminal step (Returns related) := by
  intro _ _ _ _ observed
  obtain ⟨_, _, found, _, _⟩ := observed
  exact returned_stuck found

theorem return_of_outcome {related : OpenCall.ResultRel} {i : Nat}
    {initial last : Example18.Pool} {vt : Source.Result}
    (outcome : FiniteOutcome targetStep sourceStep (Returns related) i initial last)
    (returned : last.threads[i]? = some (.inr vt)) :
    ∃ sourceEnd vs, Replay sourceStep i initial sourceEnd ∧
      sourceEnd.threads[i]? = some (.inr vs) ∧ related vt vs := by
  obtain ⟨sourceEnd, replay, progress | ⟨atT, atS, foundT, foundS, agree⟩⟩ := outcome
  · obtain ⟨_, step⟩ := progress
    exact False.elim (returned_stuck returned step)
  · cases Sum.inr.inj (Option.some.inj (returned.symm.trans foundT))
    exact ⟨sourceEnd, atS, replay, foundS, agree⟩

theorem return_initialized {p : Position Phase} {n : Nat} {last : Example18.Pool}
    {vt : Source.Result} {related : OpenCall.ResultRel}
    (projection : ∀ p, post p ⊢ ⌜Returns related p.slot p.target p.source⌝)
    (run : Concurrent.PoolSteps targetStep p.target (List.replicate n p.slot) last)
    (returned : last.threads[p.slot]? = some (.inr vt))
    (init : ⊢ |==> (Input sourceStep world localResources p ∗ Sim targetStep sourceStep world localResources post p)) :
    ∃ sourceEnd vs, Replay sourceStep p.slot p.source sourceEnd ∧
      sourceEnd.threads[p.slot]? = some (.inr vs) ∧ related vt vs :=
  return_of_outcome
    (finite_initialized (observe := Returns related) (returns_terminal targetStep related) projection run init)
    returned

theorem singleton_schedule {step : Step} {p q : Example18.Pool} {schedule : List Nat}
    (one : p.threads.length = 1) (run : Concurrent.PoolSteps step p schedule q) :
    q.threads.length = 1 ∧ schedule = List.replicate schedule.length 0 := by
  induction run with
  | refl => exact ⟨one, rfl⟩
  | cons first _ ih =>
    cases first with
    | @run code out state found edge =>
      have inside := (List.getElem?_eq_some_iff.mp found).1
      have zero := Nat.lt_one_iff.mp (one ▸ inside)
      obtain ⟨length, only⟩ := ih (by simpa only [Concurrent.Pool.replace, List.length_set] using one)
      exact ⟨length, by rw [List.length_cons, List.replicate_succ, ← only, zero]⟩

theorem singleton_adequacy {p : Position Phase} {related : OpenCall.ResultRel}
    (slot : p.slot = 0) (one : p.target.threads.length = 1)
    (projection : ∀ p, post p ⊢ ⌜Returns related p.slot p.target p.source⌝)
    (init : ⊢ |==> (Input sourceStep world localResources p ∗ Sim targetStep sourceStep world localResources post p)) :
    Concurrent.PoolSafe targetStep p.target ∧
      ∀ {schedule : List Nat} {last : Example18.Pool} {vt : Source.Result},
        Concurrent.PoolSteps targetStep p.target schedule last →
        last.threads[0]? = some (.inr vt) →
        ∃ sourceEnd vs, Replay sourceStep 0 p.source sourceEnd ∧
          sourceEnd.threads[0]? = some (.inr vs) ∧ related vt vs := by
  constructor
  · intro schedule last reached i code found
    obtain ⟨length, selections⟩ := singleton_schedule one reached
    have zero : i = 0 := Nat.lt_one_iff.mp (length ▸ (List.getElem?_eq_some_iff.mp found).1)
    subst i
    have trace : Concurrent.PoolSteps targetStep p.target (List.replicate schedule.length p.slot) last := by
      rw [slot, ← selections]
      exact reached
    obtain ⟨sourceEnd, _, next | observed⟩ :=
      finite_initialized (observe := Returns related) (returns_terminal targetStep related) projection trace init
    · obtain ⟨_, step⟩ := next
      rw [slot] at step
      cases step with
      | run lookup edge =>
        cases Sum.inl.inj (Option.some.inj (lookup.symm.trans found))
        exact ⟨_, _, edge⟩
    · obtain ⟨_, _, returned, _, _⟩ := observed
      rw [slot] at returned
      cases found.symm.trans returned
  · intro schedule last vt reached returned
    obtain ⟨_, selections⟩ := singleton_schedule one reached
    have trace : Concurrent.PoolSteps targetStep p.target (List.replicate schedule.length p.slot) last := by
      rw [slot, ← selections]
      exact reached
    have actual : last.threads[p.slot]? = some (.inr vt) := by rw [slot, returned]
    obtain ⟨sourceEnd, vs, replay, found, agree⟩ := return_initialized projection trace actual init
    rw [slot] at replay found
    exact ⟨sourceEnd, vs, replay, found, agree⟩

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.Adequacy
