module

public import Silmaril.Logic.LinArith.Optimization.Examples
import Lean

open Silmaril.Logic.LinArith.Optimization

run_elab do
  let allowed : Array Lean.Name := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``commonDenominator_pos, ``rowOfRat_sat, ``rowOfRat_holds, ``Objective.ofRat_eval,
      ``nonnegativeRow_sat, ``nonpositiveRow_sat, ``Problem.lp_feasible_iff, ``Problem.ilp_feasible_iff,
      ``Problem.project_lift, ``Problem.lift_satisfies_iff, ``Problem.lpTranslation, ``Problem.ilpTranslation,
      ``Minimization.Translation.feasible_iff, ``Minimization.isMin_iff_isApproxMin_zero,
      ``Minimization.Translation.lift_approx_iff, ``Minimization.Translation.project_approx_iff,
      ``Minimization.Translation.lift_min_iff, ``Minimization.Translation.project_min_iff,
      ``Problem.standard_rowCount, ``Problem.standard_entryCount,
      ``Examples.lp_min, ``Examples.lp_approx, ``Examples.lp_approx_too_small,
      ``Examples.ilp_min, ``Examples.ilp_approx, ``Examples.ilp_approx_too_small,
      ``Examples.standard_lp_min, ``Examples.standard_lp_approx, ``Examples.standard_ilp_min,
      ``Examples.standard_ilp_approx, ``Examples.exact_costs, ``Examples.sparse_sizes,
      ``Examples.sparse_bit_budgets, ``Examples.halfIntegral_standard_lp_feasible,
      ``Examples.halfIntegral_standard_ilp_infeasible] do
    for ax in (← Lean.collectAxioms decl) do
      unless allowed.contains ax do
        throwError "Unexpected axiom in {decl}: {ax}"
