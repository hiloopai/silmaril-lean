module

public import Silmaril.Automata.CA.Defs
import Silmaril.Proofs.Automata.CA.Basic

public section
namespace Silmaril.Automata.CA

universe u

/-- Agreement on the declared offsets suffices for the next state at `p`. -/
theorem Rule.step_congr {State : Type u} (rule : Rule State) {a b : Config State} {p : Cell}
    (agree : ∀ d ∈ rule.offsets, a (p.add d) = b (p.add d)) :
    rule.step a p = rule.step b p := by
  exact congrArg rule.update (funext fun d => agree d.val d.property)

theorem Rule.step_translate {State : Type u} (rule : Rule State) (shift : Cell)
    (config : Config State) :
    rule.step (config.translate shift) = (rule.step config).translate shift :=
  Proofs.step_translate rule shift config

theorem Rule.evolve_translate {State : Type u} (rule : Rule State) (ticks : Nat) (shift : Cell)
    (config : Config State) :
    rule.evolve ticks (config.translate shift) = (rule.evolve ticks config).translate shift :=
  Proofs.evolve_translate rule ticks shift config

theorem Pattern.translate_toConfig (shift : Cell) (pattern : Pattern) :
    (pattern.translate shift).toConfig = pattern.toConfig.translate shift :=
  Proofs.translate_toConfig shift pattern

theorem Pattern.mem_candidates {rule : BinaryRule} {pattern : Pattern} {p : Cell} :
    p ∈ pattern.candidates rule ↔ ∃ d ∈ rule.offsets, p.add d ∈ pattern :=
  Proofs.mem_candidates

theorem Pattern.step_toConfig (rule : BinaryRule) (pattern : Pattern) :
    (pattern.step rule).toConfig = rule.toRule.step pattern.toConfig :=
  Proofs.step_toConfig rule pattern

/-- Sparse evolution agrees at every site with the infinite dynamics, for every tick count. -/
theorem Pattern.evolve_toConfig (rule : BinaryRule) (ticks : Nat) (pattern : Pattern) :
    (pattern.evolve rule ticks).toConfig = rule.toRule.evolve ticks pattern.toConfig :=
  Proofs.evolve_toConfig rule ticks pattern

theorem Pattern.sameCells_eq_true {left right : Pattern} :
    left.sameCells right = true ↔ left.toConfig = right.toConfig :=
  Proofs.sameCells_eq_true

end Silmaril.Automata.CA
