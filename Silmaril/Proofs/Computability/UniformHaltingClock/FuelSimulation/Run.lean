module

public import Silmaril.Computability.UniformHaltingClock.FuelSimulation.Defs

public section

namespace Silmaril.Proofs.Computability.UniformHaltingClock.FuelSimulation

open Silmaril.Computability
open Silmaril.Computability.UniformHaltingClock
open Silmaril.Computability.UniformHaltingClock.FuelSimulation
open Turing.TM2 (stepAux)

private theorem updateSource (source : Program) (contents : ∀ k, List (source.tm.Γ k))
    (ticks : List Unit) (k : source.tm.K) (value : List (source.tm.Γ k)) :
    @Function.update _ _ (program source).tm.kDecidableEq (withFuel source contents ticks) (some k) value =
      withFuel source (@Function.update _ _ source.tm.kDecidableEq contents k value) ticks :=
  (@Option.rec_update _ (fun k => List (Alphabet source k)) source.tm.kDecidableEq
    ticks contents k value).symm

private theorem updateFuel (source : Program) (contents : ∀ k, List (source.tm.Γ k))
    (ticks rest : List Unit) :
    @Function.update _ _ (program source).tm.kDecidableEq (withFuel source contents ticks) none rest =
      withFuel source contents rest := by
  funext key
  cases key with
  | none => exact Function.update_self ..
  | some k => exact Function.update_of_ne (Option.some_ne_none k) ..

private theorem liftStepAux (source : Program) (stmt : source.tm.Stmt) (state : source.tm.σ)
    (contents : ∀ k, List (source.tm.Γ k)) (ticks : List Unit) :
    @stepAux _ _ _ _ (program source).tm.kDecidableEq (liftStmt source stmt)
        (state, true) (withFuel source contents ticks) =
      embed source (@stepAux _ _ _ _ source.tm.kDecidableEq stmt state contents) ticks := by
  induction stmt generalizing state contents with
  | push k f next ih =>
    change @stepAux _ _ _ _ (program source).tm.kDecidableEq (liftStmt source next) (state, true)
      (@Function.update _ _ (program source).tm.kDecidableEq (withFuel source contents ticks)
        (some k) (f state :: contents k)) = _
    exact (congrArg _ (updateSource source contents ticks k _)).trans (ih ..)
  | pop k f next ih =>
    change @stepAux _ _ _ _ (program source).tm.kDecidableEq (liftStmt source next)
      (f state (contents k).head?, true)
      (@Function.update _ _ (program source).tm.kDecidableEq (withFuel source contents ticks)
        (some k) (contents k).tail) = _
    exact (congrArg _ (updateSource source contents ticks k _)).trans (ih ..)
  | peek _ _ _ ih | load _ _ ih =>
    simp only [liftStmt, stepAux]
    exact ih ..
  | branch test _ _ yes no =>
    cases h : test state <;> simp only [liftStmt, stepAux, h, Bool.cond_false, Bool.cond_true]
    · exact no ..
    · exact yes ..
  | goto | halt => rfl

private def timeout (source : Program) (cfg : source.tm.Cfg) : (program source).tm.Cfg :=
  ⟨none, (cfg.var, false), withFuel source cfg.stk []⟩

private theorem stepEmbed (source : Program) (cfg : source.tm.Cfg) (ticks : List Unit) :
    (program source).tm.step (embed source cfg ticks) =
      match source.tm.step cfg with
      | none => none
      | some next =>
        match ticks with
        | [] => some (timeout source cfg)
        | _ :: rest => some (embed source next rest) := by
  rcases cfg with ⟨label, state, contents⟩
  cases label with
  | none => rfl
  | some label =>
    cases ticks with
    | nil => rfl
    | cons tick rest =>
      change some (@stepAux _ _ _ _ (program source).tm.kDecidableEq (guardedStmt source label)
        (state, true) (withFuel source contents (tick :: rest))) =
          some (embed source (@stepAux _ _ _ _ source.tm.kDecidableEq (source.tm.m label) state contents) rest)
      apply congrArg some
      change @stepAux _ _ _ _ (program source).tm.kDecidableEq (liftStmt source (source.tm.m label))
        (state, true) (@Function.update _ _ (program source).tm.kDecidableEq
          (withFuel source contents (tick :: rest)) none rest) = _
      exact (congrArg _ (updateFuel source contents (tick :: rest) rest)).trans
        (liftStepAux source (source.tm.m label) state contents rest)

private theorem runEmbedded (source : Program) (start : source.tm.Cfg) (ticks : List Unit) :
    ∃ steps final, (program source).Path steps (embed source start ticks) final ∧
      (program source).tm.step final = none ∧ steps ≤ ticks.length + 1 ∧
      Matches source start ticks.length steps (result source final.var) := by
  have halted (cfg : source.tm.Cfg) (fuel : List Unit) (terminal : source.tm.step cfg = none) :
      ∃ steps final, (program source).Path steps (embed source cfg fuel) final ∧
        (program source).tm.step final = none ∧ steps ≤ fuel.length + 1 ∧
        Matches source cfg fuel.length steps (result source final.var) := by
    refine ⟨0, embed source cfg fuel, .nil _, ?_, Nat.zero_le _, ?_⟩
    · rw [stepEmbed, terminal]
    · change (reference source).firstHaltWithin? cfg fuel.length = some 0 ∧ _
      exact ⟨(reference source).firstHaltWithin?_eq_some.mpr ⟨⟨cfg, .nil _, terminal⟩, Nat.zero_le _⟩,
        cfg, .nil _, terminal, rfl⟩
  induction ticks generalizing start with
  | nil =>
    cases edge : source.tm.step start with
    | none => exact halted start [] edge
    | some next =>
      have move : (program source).tm.step (embed source start []) = some (timeout source start) := by
        rw [stepEmbed, edge]
      refine ⟨1, timeout source start, .cons move (.nil _), rfl, Nat.le_refl _, ?_⟩
      refine ⟨?_, rfl, start, next, .nil _, edge⟩
      have refEdge : (reference source).step start = some next := edge
      rw [StepMachine.firstHaltWithin?, refEdge]
      rfl
  | cons tick rest ih =>
    cases edge : source.tm.step start with
    | none => exact halted start (tick :: rest) edge
    | some next =>
      have move : (program source).tm.step (embed source start (tick :: rest)) =
          some (embed source next rest) := by rw [stepEmbed, edge]
      obtain ⟨steps, final, path, terminal, bound, agrees⟩ := ih next
      refine ⟨steps + 1, final, .cons move path, terminal, Nat.succ_le_succ bound, ?_⟩
      have referenceStep : (reference source).firstHaltWithin? start (tick :: rest).length =
          ((reference source).firstHaltWithin? next rest.length).map Nat.succ := by
        have refEdge : (reference source).step start = some next := edge
        rw [StepMachine.firstHaltWithin?, refEdge]
        rfl
      cases answer : result source final.var with
      | none =>
        rw [answer] at agrees
        rcases agrees with ⟨miss, exactTime, live, successor, sourcePath, stillLive⟩
        exact ⟨referenceStep.trans (congrArg (Option.map Nat.succ) miss), congrArg Nat.succ exactTime,
          live, successor, .cons edge sourcePath, stillLive⟩
      | some value =>
        rw [answer] at agrees
        rcases agrees with ⟨hit, endState, sourcePath, sourceHalt, sourceAnswer⟩
        exact ⟨referenceStep.trans (congrArg (Option.map Nat.succ) hit),
          endState, .cons edge sourcePath, sourceHalt, sourceAnswer⟩

private theorem initializedEmbed {source : Program} {start : source.tm.Cfg} {fuel : Nat}
    {ready : (program source).tm.Cfg} (initialized : Initialized source start fuel ready) :
    ready = embed source start (ready.stk none) := by
  rcases ready with ⟨label, state, contents⟩
  have contentsEq : contents = withFuel source start.stk (contents none) := by
    funext key
    cases key with
    | none => rfl
    | some k => exact initialized.sourceStacks k
  have labelEq : label = start.l := initialized.label
  have stateEq : state = (start.var, true) := initialized.control
  cases labelEq
  cases stateEq
  exact congrArg (Turing.TM2.Cfg.mk _ _) contentsEq

theorem run {source : Program} {start : source.tm.Cfg} {fuel : Nat}
    {ready : (program source).tm.Cfg} (initialized : Initialized source start fuel ready) :
    ∃ steps final, (program source).Path steps ready final ∧ (program source).tm.step final = none ∧
      steps ≤ fuel + 1 ∧ Matches source start fuel steps (result source final.var) := by
  obtain ⟨steps, final, path, terminal, bound, agrees⟩ := runEmbedded source start (ready.stk none)
  have fuelEq := initialized.fuelLength
  exact ⟨steps, final, initializedEmbed initialized ▸ path, terminal, fuelEq ▸ bound, fuelEq ▸ agrees⟩

theorem runInput {source : Program} {encoding : InputEncoding} {n fuel : Nat}
    {ready : (program source).tm.Cfg}
    (initialized : Initialized source ((source.machine encoding).initial n) fuel ready) :
    ∃ steps final, (program source).Path steps ready final ∧ (program source).tm.step final = none ∧
      steps ≤ fuel + 1 ∧ (program source).answer final.var = (source.machine encoding).simulator.run n fuel ∧
      Matches source ((source.machine encoding).initial n) fuel steps (result source final.var) := by
  let machine := source.machine encoding
  obtain ⟨steps, final, path, terminal, bound, agrees⟩ := run initialized
  refine ⟨steps, final, path, terminal, bound, ?_, agrees⟩
  have referenceEq : (reference source).firstHaltWithin? (machine.initial n) fuel =
      machine.firstHaltWithin? (machine.initial n) fuel :=
    Option.ext fun _ => (reference source).firstHaltWithin?_eq_some.trans
      machine.firstHaltWithin?_eq_some.symm
  have flagEq : (program source).answer final.var = (result source final.var).isSome := by
    change final.var.2 = (if final.var.2 then some (source.answer final.var.1) else none).isSome
    cases final.var.2 <;> rfl
  calc
    _ = (result source final.var).isSome := flagEq
    _ = ((reference source).firstHaltWithin? (machine.initial n) fuel).isSome := by
      cases outcome : result source final.var <;> rw [outcome] at agrees <;>
        exact (congrArg Option.isSome agrees.1).symm
    _ = machine.simulator.run n fuel := congrArg Option.isSome referenceEq

end Silmaril.Proofs.Computability.UniformHaltingClock.FuelSimulation
