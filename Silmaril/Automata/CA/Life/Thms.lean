module

public import Silmaril.Automata.CA.Life.Defs
public import Silmaril.Automata.CA.Thms
import Silmaril.Proofs.Automata.CA.Life

public section
namespace Silmaril.Automata.CA.Life

theorem moore_length : moore.length = 8 := rfl

theorem moore_nodup : moore.Nodup := by decide

theorem mem_moore (d : Cell) : d ∈ moore ↔
    -1 ≤ d.1 ∧ d.1 ≤ 1 ∧ -1 ≤ d.2 ∧ d.2 ≤ 1 ∧ d ≠ (0, 0) := Proofs.mem_moore d

theorem step_eq (config : Config Bool) (p : Cell) :
    rule.toRule.step config p = nextState (config p) (liveNeighbors config p) :=
  Proofs.step_eq config p

theorem step_alive_iff (config : Config Bool) (p : Cell) :
    rule.toRule.step config p = true ↔
      liveNeighbors config p = 3 ∨ (config p = true ∧ liveNeighbors config p = 2) := by
  simp [step_eq, nextState]

/-- The block is a still life on the infinite plane. -/
theorem block_still : rule.toRule.step block.toConfig = block.toConfig := Proofs.block_still

theorem blinker_step : rule.toRule.step blinker.toConfig = blinkerVertical.toConfig :=
  Proofs.blinker_step

theorem blinkerVertical_step : rule.toRule.step blinkerVertical.toConfig = blinker.toConfig :=
  Proofs.blinkerVertical_step

/-- The two phases are distinct, so the blinker has period two. -/
theorem blinker_phases_ne : blinker.toConfig ≠ blinkerVertical.toConfig :=
  Proofs.blinker_phases_ne

/-- After four generations the glider has moved by `(1, 1)` on the plane. -/
theorem glider_four :
    rule.toRule.evolve 4 glider.toConfig = glider.toConfig.translate (1, 1) := Proofs.glider_four

end Silmaril.Automata.CA.Life
