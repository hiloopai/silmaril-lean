module

public import Silmaril.Computability.UniformHaltingClock.Initialization.Defs

public section

namespace Silmaril.Proofs.Computability.UniformHaltingClock.Initialization

open Silmaril.Computability
open Silmaril.Computability.UniformHaltingClock
open Silmaril.Computability.UniformHaltingClock.Initialization
open Turing.TM2 (stepAux)

private theorem updateBody {body : Program} (setup : Setup body)
    (contents : ∀ k, List (body.tm.Γ k)) (scratch : List setup.Scratch)
    (k : body.tm.K) (value : List (body.tm.Γ k)) :
    @Function.update _ _ setup.program.tm.kDecidableEq (Setup.withScratch setup contents scratch) (some k) value =
      Setup.withScratch setup (@Function.update _ _ body.tm.kDecidableEq contents k value) scratch :=
  (@Option.rec_update _ (fun k => List (Alphabet body setup.Scratch k)) body.tm.kDecidableEq
    scratch contents k value).symm

private theorem liftStepAux {body : Program} (setup : Setup body)
    (stmt : body.tm.Stmt) (state : body.tm.σ) (contents : ∀ k, List (body.tm.Γ k))
    (memory : setup.Memory) (scratch : List setup.Scratch) :
    @stepAux _ _ _ _ setup.program.tm.kDecidableEq (Setup.liftStmt setup stmt)
        (state, memory) (Setup.withScratch setup contents scratch) =
      Setup.embed setup (@stepAux _ _ _ _ body.tm.kDecidableEq stmt state contents) memory scratch := by
  induction stmt generalizing state contents with
  | push k f next ih =>
    change @stepAux _ _ _ _ setup.program.tm.kDecidableEq (Setup.liftStmt setup next) (state, memory)
      (@Function.update _ _ setup.program.tm.kDecidableEq (Setup.withScratch setup contents scratch)
        (some k) (f state :: contents k)) = _
    exact (congrArg _ (updateBody setup contents scratch k _)).trans (ih ..)
  | pop k f next ih =>
    change @stepAux _ _ _ _ setup.program.tm.kDecidableEq (Setup.liftStmt setup next)
      (f state (contents k).head?, memory)
      (@Function.update _ _ setup.program.tm.kDecidableEq (Setup.withScratch setup contents scratch)
        (some k) (contents k).tail) = _
    exact (congrArg _ (updateBody setup contents scratch k _)).trans (ih ..)
  | peek _ _ _ ih | load _ _ ih =>
    simp only [Setup.liftStmt, stepAux]
    exact ih ..
  | branch test _ _ yes no =>
    cases h : test state <;> simp only [Setup.liftStmt, stepAux, h, Bool.cond_false, Bool.cond_true]
    · exact no ..
    · exact yes ..
  | goto | halt => rfl

theorem stepEmbed {body : Program} (setup : Setup body) (cfg : body.tm.Cfg)
    (memory : setup.Memory) (scratch : List setup.Scratch) :
    setup.program.tm.step (Setup.embed setup cfg memory scratch) =
      (body.tm.step cfg).map (fun next => Setup.embed setup next memory scratch) := by
  rcases cfg with ⟨label, state, contents⟩
  cases label with
  | none => rfl
  | some label => exact congrArg some (liftStepAux setup (body.tm.m label) state contents memory scratch)

private theorem liftPath {body : Program} (setup : Setup body) {steps : Nat} {start final : body.tm.Cfg}
    (path : body.Path steps start final) (memory : setup.Memory) (scratch : List setup.Scratch) :
    setup.program.Path steps (Setup.embed setup start memory scratch) (Setup.embed setup final memory scratch) := by
  induction path with
  | nil => exact .nil _
  | cons edge _ ih =>
    exact .cons ((stepEmbed setup _ memory scratch).trans (congrArg (Option.map _) edge)) ih

theorem composedRuns {source : Program} (setup : Setup (FuelSimulation.program source))
    (encoding : InputEncoding) (kind : ClockKind) (clock overhead : PolynomialClock) (time : Nat → Nat)
    (prepares : setup.Prepares encoding (kind.budget clock) time)
    (bound : ∀ size, time size + (kind.budget clock size + 1) ≤
      overhead.budget (size + kind.budget clock size)) :
    ∀ n,
      let fuel := kind.budget clock (encoding.size n)
      ∃ prepSteps simSteps ready final,
        setup.program.Path prepSteps ((setup.program.machine encoding).initial n) ready ∧
        ready.l = some (.inr source.tm.main) ∧ (ready.stk (some none)).length = fuel ∧
        setup.program.Path simSteps ready final ∧ setup.program.tm.step final = none ∧
        setup.program.answer final.var = (source.machine encoding).simulator.run n fuel ∧
        prepSteps + simSteps ≤ overhead.budget (encoding.size n + fuel) := by
  intro n
  obtain ⟨prepSteps, ready, memory, scratch, prepPath, initialized, prepBound⟩ := prepares n
  obtain ⟨simSteps, final, simPath, halt, simBound, answer, _⟩ := FuelSimulation.run_input initialized
  refine ⟨prepSteps, simSteps, Setup.embed setup ready memory scratch, Setup.embed setup final memory scratch,
    prepPath, ?_, initialized.fuelLength, liftPath setup simPath memory scratch, ?_, answer,
    (Nat.add_le_add prepBound simBound).trans (bound (encoding.size n))⟩
  · exact congrArg (Option.map Sum.inr) initialized.label
  · rw [stepEmbed setup, halt]
    rfl

end Silmaril.Proofs.Computability.UniformHaltingClock.Initialization
