module

public import Silmaril.Calculi.MLIRSSA.Ordered.Loops.Captures.Recursive.Compiler
import Silmaril.Proofs.Calculi.MLIRSSA.Ordered.Loops.Captures.Recursive.Native

/-! # Agreement on the native scalar SCF fragment -/

public section

namespace Silmaril.MLIRSSA.Ordered.Loops.Captures.Recursive

open Silmaril.MLIR
open Traces (target treeObserves)

variable {O : Pure.OpSignature} (M : Model (Instr O)) {Γ R : Ctx}
  (q : SCF.IfWhile.Program O Γ R) (x : Arith.Env Γ) (s : M.State)

theorem embed_eq : behavior M (embed q) x s = native M q x s :=
  Proofs.embed_eq M x q s

/-- Two routes from the original grammar to λ_iter agree at every reply. -/
theorem embed_lower :
    target M (lower (embed q)) (input M x) s = target M (Captures.lower q) (input M x) s := by
  rw [lower_tree, embed_eq, Captures.lower_tree]

variable (ev : Pure.Eval O)

/-- Recover the original pure SCF returns at some finite budget. -/
theorem embed_returns_iff (y : Arith.Env R) :
    (∃ es, treeObserves (target (total ev) (lower (embed q)) (input (total ev) x) ())
      (.after es (.returned (answer ev y)))) ↔ ∃ n, q.run ev x n = some y := by
  erw [embed_lower, Captures.returns_iff]

theorem embed_diverges_iff :
    (Traces.system (total ev) (row R)).Div (target (total ev) (lower (embed q)) (input (total ev) x) ()) ↔
      q.Diverges ev x := by
  erw [embed_lower, Captures.diverges_iff]

end Silmaril.MLIRSSA.Ordered.Loops.Captures.Recursive
