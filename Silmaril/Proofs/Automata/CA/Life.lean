module

public import Silmaril.Automata.CA.Life.Defs
import Silmaril.Automata.CA.Thms

public section
namespace Silmaril.Automata.CA.Life.Proofs

theorem mem_moore (d : Cell) : d ∈ moore ↔
    -1 ≤ d.1 ∧ d.1 ≤ 1 ∧ -1 ≤ d.2 ∧ d.2 ≤ 1 ∧ d ≠ (0, 0) := by
  rcases d with ⟨x, y⟩
  simp only [moore, List.mem_cons, List.not_mem_nil, or_false, ne_eq, Prod.mk.injEq]
  omega

theorem step_eq (config : Config Bool) (p : Cell) :
    rule.toRule.step config p = nextState (config p) (liveNeighbors config p) := by
  have center : p.add (0, 0) = p := by
    apply Prod.ext <;> simp [Cell.add]
  simp only [Rule.step, rule, center, liveNeighbors]
  rw [List.countP_attach (p := fun d => config (p.add d))]

theorem block_still : rule.toRule.step block.toConfig = block.toConfig := by
  rw [← Pattern.step_toConfig]
  exact Pattern.sameCells_eq_true.mp (by decide)

theorem blinker_step : rule.toRule.step blinker.toConfig = blinkerVertical.toConfig := by
  rw [← Pattern.step_toConfig]
  exact Pattern.sameCells_eq_true.mp (by decide)

theorem blinkerVertical_step : rule.toRule.step blinkerVertical.toConfig = blinker.toConfig := by
  rw [← Pattern.step_toConfig]
  exact Pattern.sameCells_eq_true.mp (by decide)

theorem blinker_phases_ne : blinker.toConfig ≠ blinkerVertical.toConfig := by
  intro same
  have h := congrFun same (-1, 0)
  contradiction

theorem glider_four :
    rule.toRule.evolve 4 glider.toConfig = glider.toConfig.translate (1, 1) := by
  rw [← Pattern.evolve_toConfig, ← Pattern.translate_toConfig]
  exact Pattern.sameCells_eq_true.mp (by decide)

end Silmaril.Automata.CA.Life.Proofs
