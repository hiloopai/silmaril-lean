module

public import Silmaril.Semantics.SQLite.Relational.Addition.Defs
import Silmaril.Proofs.Semantics.SQLite.Relational.Addition.Laws

public section

namespace Silmaril.SQLite.Relational.Addition

open Substitution

/-- `Substitution.sqlArith` adds two INTEGER values exactly when their sum fits
in a signed 64-bit integer. SQLite 3.54.1 switches to floating point on overflow
(`lang_expr.html` lines 2564–2567). -/
theorem sqlArith_add_exact (a b : Int64)
    (lo : -9223372036854775808 ≤ a.toInt + b.toInt)
    (hi : a.toInt + b.toInt ≤ 9223372036854775807) :
    ∃ n : Int64, n.toInt = a.toInt + b.toInt ∧
      sqlArith .add (.integer a) (.integer b) = .ok (.integer n) :=
  Proofs.sqlArith_add_exact_proof a b lo hi

/-- Every bounded addition tree evaluates to the same INTEGER in every row.
Reading that INTEGER back gives the tree's mathematical value (`Task.evalExact`). -/
theorem eval_exact (e : ClosedExpr) (z : Int) (h : BoundedSum e z) :
    ∃ n : Int64, n.toInt = z ∧ ∀ row : RowEnv, ClosedExpr.eval row e = .ok (.integer n) :=
  Proofs.eval_exact_proof e z h

/-- For a `BoundedSum`, `selectOne` puts the exact INTEGER from `eval_exact`
in a single row with one cell (`Task.selectExact`). -/
theorem select_exact :
  ∀ (e : ClosedExpr) (z : Int), BoundedSum e z →
    ∃ n : Int64, n.toInt = z ∧ selectOne e = .ok [[.integer n]] :=
  Proofs.select_exact_proof

end Silmaril.SQLite.Relational.Addition
