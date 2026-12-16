module

public import Silmaril.Calculi.MLIRSSA.Ordered.Loops.Captures.Models
import Silmaril.Proofs.Calculi.MLIRSSA.Ordered.Loops.Captures.Program

/-!
# Translation validation for capturing native SCF

Use `lower_iff` for ordered observations and `candidate_iff` to
test an independent λ_iter term. With total scalar operations,
`returns_iff` and `diverges_iff` connect the generated term to
the original native SCF evaluator.
-/

public section

namespace Silmaril.MLIRSSA.Ordered.Loops.Captures

open Silmaril.MLIR
open Traces (target treeObserves outputs)

variable {O : Pure.OpSignature} (ev : Pure.Eval O) {I R : List Arith.Width}
  (p : SCF.IfWhile.Program O I R) (x : Arith.Env I)

local notation "M" => total ev

/-- The original pure evaluator accounts for all finite outcomes. -/
theorem pure_outputs (r : Result M (row R)) :
    r ∈ outputs M (native M p x ()) ↔ ∃ n y, p.run ev x n = some y ∧ r = answer ev y :=
  Proofs.pure_outputs ev p x r

/-- Forgetting the calls recovers exactly the results at some native
budget. Neither lowering nor trace comparison takes a budget. -/
theorem returns_iff (y : Arith.Env R) :
    (∃ es, treeObserves (target M (lower p) (input M x) ()) (.after es (.returned (answer ev y)))) ↔
      ∃ n, p.run ev x n = some y := by
  erw [lower_tree, ← Traces.mem_outputs]
  exact Proofs.pure_returns ev p x y

/-- Total, deterministic operations rule out blocked requests and
competing runs. Exhaustion of every SCF budget then means divergence. -/
theorem diverges_iff :
    (Traces.system M (row R)).Div (target M (lower p) (input M x) ()) ↔ p.Diverges ev x := by
  erw [lower_tree]
  exact Proofs.pure_diverges ev p x

/-- Cross-check against the existing SCF-to-CF lowering. -/
theorem cfg_returns_iff (y : Arith.Env R) :
    answer ev y ∈ (interpretation M).interp (lower p) (.unit, (input M x, ())) ↔
      ∃ n, p.lower.run ev n x = some y := by
  erw [finite_eq, p.lower_returns_iff]
  exact Proofs.pure_returns ev p x y

theorem cfg_diverges_iff :
    InfiniteTrace Traces.Moves (Traces.start M (close p) (input M x) ()) ↔ p.lower.Diverges ev x := by
  erw [infinite_iff, p.lower_diverges_iff]
  exact Proofs.pure_diverges ev p x

end Silmaril.MLIRSSA.Ordered.Loops.Captures
