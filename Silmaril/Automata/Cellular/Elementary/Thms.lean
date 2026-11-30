module

public import Silmaril.Automata.Cellular.Elementary.Defs
import Silmaril.Proofs.Automata.Cellular.Elementary.Correctness

public section

namespace Silmaril.Automata.Cellular.Elementary

/-- Every Wolfram code is recovered by encoding its decoded rule. -/
theorem ruleNumber_localRule (number : RuleNumber) : ruleNumber (localRule number) = number :=
  Silmaril.Proofs.Automata.Cellular.Elementary.ruleNumber_localRule number

/-- Every Boolean rule on three cells has a Wolfram code that decodes to that rule. -/
theorem localRule_ruleNumber (rule : LocalRule) : localRule (ruleNumber rule) = rule :=
  Silmaril.Proofs.Automata.Cellular.Elementary.localRule_ruleNumber rule

theorem ruleOfNat_val (number : RuleNumber) : ruleOfNat number.val = some number := by
  simp [ruleOfNat, number.isLt]

theorem ruleOfNat_eq_none (n : Nat) : ruleOfNat n = none ↔ 256 ≤ n := by
  by_cases h : n < 256 <;> simp [ruleOfNat, h] <;> omega

/-- The exact Rule 110 local update for all eight neighborhoods. -/
theorem rule110_local (left center right : Bool) :
    localRule rule110 left center right =
      ((center || right) && !(left && center && right)) := by
  cases left <;> cases center <;> cases right <;> rfl

theorem evolve_add (rule : LocalRule) (m n : Nat) (config : Config) :
    evolve rule (m + n) config = evolve rule n (evolve rule m config) :=
  Silmaril.Proofs.Automata.Cellular.Elementary.evolve_add rule m n config

/-- Agreement on the inclusive radius-`time` light cone gives the same evolved cell. -/
theorem evolve_eq_of_agree (rule : LocalRule) (time : Nat) (a b : Config) (site : Int)
    (agree : ∀ j, site - (time : Int) ≤ j → j ≤ site + (time : Int) → a j = b j) :
    evolve rule time a site = evolve rule time b site :=
  Silmaril.Proofs.Automata.Cellular.Elementary.evolve_eq_of_agree rule time a b site agree

theorem window_length (config : Config) (left : Int) (width : Nat) :
    (window config left width).length = width := by
  induction width generalizing left <;> simp [window, *]

theorem stepWindow_length (rule : LocalRule) (cells : List Bool) :
    (stepWindow rule cells).length = cells.length - 2 :=
  Silmaril.Proofs.Automata.Cellular.Elementary.stepWindow_length rule cells

theorem evolveWindow_length (rule : LocalRule) (time : Nat) (cells : List Bool) :
    (evolveWindow rule time cells).length = cells.length - 2 * time :=
  Silmaril.Proofs.Automata.Cellular.Elementary.evolveWindow_length rule time cells

theorem stepWindow_window (rule : LocalRule) (config : Config) (left : Int) (width : Nat) :
    stepWindow rule (window config left (width + 2)) =
      window (step rule config) (left + 1) width :=
  Silmaril.Proofs.Automata.Cellular.Elementary.stepWindow_window rule config left width

/-- A finite row with `time` cells of margin on each side gives the same surviving
window as any whole-line configuration with that initial row. -/
theorem evolveWindow_window (rule : LocalRule) (time : Nat) (config : Config)
    (left : Int) (width : Nat) :
    evolveWindow rule time (window config left (width + 2 * time)) =
      window (evolve rule time config) (left + (time : Int)) width :=
  Silmaril.Proofs.Automata.Cellular.Elementary.evolveWindow_window rule time config left width

/-- Sampling the initial light cone and running finite evolution gives the requested
window of the whole-line evolution. -/
theorem observe_correct (rule : LocalRule) (time : Nat) (config : Config) (left : Int)
    (width : Nat) :
    observe rule time config left width = window (evolve rule time config) left width := by
  rw [observe, evolveWindow_window, Int.sub_add_cancel]

theorem observe_length (rule : LocalRule) (time : Nat) (config : Config) (left : Int)
    (width : Nat) : (observe rule time config left width).length = width := by
  rw [observe_correct, window_length]

end Silmaril.Automata.Cellular.Elementary
