module

public import Silmaril.Numeric.Approx.Constants.Defs
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds

/-! # Rational bounds proved from Mathlib's real functions -/

namespace Silmaril.Proofs.Numeric.Approx.Constants

open Silmaril.Numeric.Approx.Constants

-- Supply rational witnesses to Mathlib's half-angle tactics. They check each
-- squared inequality as well as the final bound. The generator is not trusted.
open Lean in
private meta def witnesses (up : Bool) : MacroM (Array (TSyntax `term)) := do
  let scale := 10 ^ 85
  let mut n := 0
  let mut terms := #[]
  for _ in [:66] do
    n := Nat.sqrt ((2 * scale + n) * scale) + if up then 1 else 0
    terms := terms.push (← `($(quote n) / $(quote scale)))
  return terms

local macro "piLower" : tactic => do
  let ws ← witnesses true
  `(tactic| pi_lower_bound [$ws,*])

local macro "piUpper" : tactic => do
  let ws ← witnesses false
  `(tactic| pi_upper_bound [$ws,*])

private theorem pi_contains : piBounds.Contains Real.pi := by
  unfold Interval.Contains piBounds Interval.decimalUnit
  push_cast
  constructor
  · piLower
  · piUpper

private theorem e_near :
    |Real.exp 1 - 2718281828459045235360287471352662497755 / 10 ^ 39| ≤ 3 / 10 ^ 39 := by
  apply Real.exp_approx_start
  iterate 36 refine Real.exp_1_approx_succ_eq (by norm_num1; rfl) (by norm_cast) ?_
  refine Real.exp_approx_end' _ (by norm_num1; rfl) _ (by norm_cast) (by simp) ?_
  norm_num1

public theorem contains (c : Constant) : c.bounds.Contains c.real := by
  cases c
  · have h := abs_le.mp e_near
    norm_num [Constant.bounds, Constant.real, Interval.Contains, Interval.decimalUnit] at *
    constructor <;> linarith
  · exact pi_contains
  · obtain ⟨hl, hu⟩ := pi_contains
    simp only [Constant.bounds, Constant.real, Interval.Contains, Rat.cast_mul, Rat.cast_ofNat]
    constructor <;> linarith
  · obtain ⟨hl, hu⟩ := pi_contains
    simp only [Constant.bounds, Constant.real, Interval.Contains, Rat.cast_div, Rat.cast_ofNat]
    constructor <;> linarith
  · unfold Constant.bounds Constant.real Interval.Contains Interval.decimalUnit
    constructor
    · rw [Real.lt_sqrt (by positivity)]
      norm_num
    · rw [Real.sqrt_lt' (by positivity)]
      norm_num

end Silmaril.Proofs.Numeric.Approx.Constants
