module

public import Silmaril.Calculi.MLIRSSA.Ordered.Loops.Traces.Defs
import Silmaril.Proofs.Calculi.MLIRSSA.Ordered.Loops.Traces.Compiler

/-! # Ordered MLIR and λ_iter agree as open action trees -/

public section

namespace Silmaril.MLIRSSA.Ordered.Loops.Traces

open Silmaril.SSA.RVSDG (Dialect)
open Silmaril.SSA.RVSDG.MLIR.Graph.Feedback (Code)

variable {V : Type} {D : Dialect.{0,0} V PUnit} (M : Model D)
  {g : Scope V} {b : Row V} {Γ : SSA.Ctx (sig D)}

/-- Tree equality holds in every ambient environment, even on replies
that the chosen primitive relations will later exclude. -/
theorem compile_tree (c : Code D g b)
    (d : (free M).interp.ctx Γ) (env : Env M g) (s : M.State) :
    (free M).interp.interp (compile c (Γ := Γ)) (d, (env, s)) = source M c env s :=
  Proofs.compile_tree M c d env s

theorem lower_tree (c : Code D g b) (env : Env M g) (s : M.State) :
    target M (lower c) env s = source M c env s :=
  compile_tree M c (Γ := []) .unit env s

/-- λ_iter equations certify open-tree equality at every input. -/
theorem validate_tree {c d : Code D g b} (h : SSA.Eqv (lower c) (lower d)) :
    source M c = source M d := by
  funext env s
  rw [← lower_tree, ← lower_tree]
  exact congrFun ((free M).interp.sound h) _

end Silmaril.MLIRSSA.Ordered.Loops.Traces
