module

public import Silmaril.Computability.UniformHaltingClock.FuelSimulation.Defs
import Silmaril.Proofs.Computability.UniformHaltingClock.FuelSimulation.Run

public section

namespace Silmaril.Computability.UniformHaltingClock.FuelSimulation

/-- From a prepared configuration, the simulator halts within `fuel + 1`
transitions. It reports either the first source halt and its answer, or timeout
at a live source configuration once the inclusive deadline has expired. -/
theorem run {source : Program} {start : source.tm.Cfg} {fuel : Nat}
    {ready : (program source).tm.Cfg} (initialized : Initialized source start fuel ready) :
    ∃ steps final, (program source).Path steps ready final ∧ (program source).tm.step final = none ∧
      steps ≤ fuel + 1 ∧ Matches source start fuel steps (result source final.var) :=
  Proofs.Computability.UniformHaltingClock.FuelSimulation.run initialized

/-- The supplied tally may be empty. An already halted source uses zero ticks. -/
theorem run_embed (source : Program) (start : source.tm.Cfg) (ticks : List Unit) :
    ∃ steps final, (program source).Path steps (embed source start ticks) final ∧
      (program source).tm.step final = none ∧ steps ≤ ticks.length + 1 ∧
      Matches source start ticks.length steps (result source final.var) :=
  run ⟨rfl, rfl, fun _ => rfl, rfl⟩

/-- For a prepared Nat input, the Boolean flag agrees with the measured-family
bounded test. `result` still distinguishes the source's Boolean answer from timeout. -/
theorem run_input {source : Program} {encoding : InputEncoding} {n fuel : Nat}
    {ready : (program source).tm.Cfg}
    (initialized : Initialized source ((source.machine encoding).initial n) fuel ready) :
    ∃ steps final, (program source).Path steps ready final ∧ (program source).tm.step final = none ∧
      steps ≤ fuel + 1 ∧ (program source).answer final.var = (source.machine encoding).simulator.run n fuel ∧
      Matches source ((source.machine encoding).initial n) fuel steps (result source final.var) :=
  Proofs.Computability.UniformHaltingClock.FuelSimulation.runInput initialized

end Silmaril.Computability.UniformHaltingClock.FuelSimulation
