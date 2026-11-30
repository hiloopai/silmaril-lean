module

public import Silmaril.Computability.UniformHaltingClock.Initialization.Defs
import Silmaril.Proofs.Computability.UniformHaltingClock.Initialization.Compose
import Silmaril.Proofs.Computability.UniformHaltingClock.Initialization.Linear

public section

namespace Silmaril.Computability.UniformHaltingClock.Initialization

/-- Adding a preparation phase preserves each body transition and leaves the
preparation memory and scratch stack unchanged during the body. -/
theorem Setup.step_embed {body : Program} (setup : Setup body) (cfg : body.tm.Cfg)
    (memory : setup.Memory) (scratch : List setup.Scratch) :
    setup.program.tm.step (setup.embed cfg memory scratch) =
      (body.tm.step cfg).map (fun next => setup.embed next memory scratch) :=
  Proofs.Computability.UniformHaltingClock.Initialization.stepEmbed setup cfg memory scratch

private theorem composedRuns {source : Program} (setup : Setup (FuelSimulation.program source))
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
        prepSteps + simSteps ≤ overhead.budget (encoding.size n + fuel) :=
  Proofs.Computability.UniformHaltingClock.Initialization.composedRuns
    setup encoding kind clock overhead time prepares bound

/-- Compose a certified initializer with the bounded simulator. A budget covering
preparation plus `fuel + 1` transitions covers the whole execution. -/
def Setup.clockedSimulation {source : Program} (setup : Setup (FuelSimulation.program source))
    (encoding : InputEncoding) (kind : ClockKind) (clock overhead : PolynomialClock) (time : Nat → Nat)
    (prepares : setup.Prepares encoding (kind.budget clock) time)
    (bound : ∀ size, time size + (kind.budget clock size + 1) ≤
      overhead.budget (size + kind.budget clock size)) : ClockedSimulation source encoding kind clock where
  decider := setup.program
  fuelStack := some none
  simulationEntry := .inr source.tm.main
  overhead := overhead
  runs := composedRuns setup encoding kind clock overhead time prepares bound

/-- The initializer uses exactly `2 * (size + 1)` transitions. At handoff the
input has its original order, every other source stack agrees with its initial
contents, and the scratch stack is empty. -/
theorem linear_prepares (source : Program) (encoding : InputEncoding) (n : Nat) :
    let start := (source.machine encoding).initial n
    ∃ ticks : List Unit,
      ticks.length = encoding.size n + 1 ∧
      (linearSetup source).program.Path (2 * (encoding.size n + 1))
        (((linearSetup source).program.machine encoding).initial n)
        ((linearSetup source).embed (FuelSimulation.embed source start ticks) none []) ∧
      FuelSimulation.Initialized source start (encoding.size n + 1) (FuelSimulation.embed source start ticks) :=
  Proofs.Computability.UniformHaltingClock.Initialization.linearPrepares source encoding n

theorem linear_clock_budget (n : Nat) : ClockKind.polynomial.budget linearClock n = n + 1 := by
  simp [ClockKind.budget, PolynomialClock.budget, linearClock]

private theorem linearContract (source : Program) (encoding : InputEncoding) :
    (linearSetup source).Prepares encoding (ClockKind.polynomial.budget linearClock) (fun n => 2 * (n + 1)) := by
  intro n
  obtain ⟨ticks, _, path, initialized⟩ := linear_prepares source encoding n
  exact ⟨_, _, none, [], path, (linear_clock_budget (encoding.size n)).symm ▸ initialized, Nat.le_refl _⟩

private theorem linearOverhead (size : Nat) :
    2 * (size + 1) + (ClockKind.polynomial.budget linearClock size + 1) ≤
      (⟨2, by decide, 1⟩ : PolynomialClock).budget (size + ClockKind.polynomial.budget linearClock size) := by
  simp only [linear_clock_budget, PolynomialClock.budget, Nat.pow_one]
  omega

/-- For any fixed source and either encoding, compile the specific `size + 1`
deadline into a certified clocked simulation. -/
def compileLinear (source : Program) (encoding : InputEncoding) :
    ClockedSimulation source encoding .polynomial linearClock :=
  (linearSetup source).clockedSimulation encoding .polynomial linearClock ⟨2, by decide, 1⟩ _
    (linearContract source encoding) linearOverhead

end Silmaril.Computability.UniformHaltingClock.Initialization
