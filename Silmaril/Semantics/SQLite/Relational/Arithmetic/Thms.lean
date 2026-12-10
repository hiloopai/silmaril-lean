module

public import Silmaril.Semantics.SQLite.Relational.Arithmetic.Defs
import Silmaril.Proofs.Semantics.SQLite.Relational.Arithmetic.Agreement

/-!
# Arithmetic expression theorems

## Mode agreement

When no intermediate arithmetic operation errors in checked mode, checked mode and SQLite
mode agree on the result. This is the fundamental soundness property: programs verified
against checked semantics (where overflow and division by zero are errors) are correct on
SQLite (where overflow promotes to REAL and division by zero returns NULL) provided the
non-error predicate holds.

## Related assumptions

* **Function implementations are shared.** Both modes call the same `FunEnv`, so
  function results agree whenever the arguments do.
* **RealOps coherence.** The `RealOps` instance is shared between modes. If a concrete
  IEEE 754 model is supplied, real arithmetic agrees by construction.
* **Integer division/remainder.** Both modes agree on division and remainder when the
  denominator is nonzero and no overflow occurs. Checked mode catches `minValue / -1`
  as overflow; SQLite promotes it to REAL. The `noOverflow` predicate excludes both
  division by zero and the `minValue / -1` case.
-/

public section

namespace Silmaril.SQLite.Relational.Arithmetic

/-- **Mode agreement on binary operations.** When the checked evaluator produces no
errors (overflow, division by zero, type error), checked and SQLite modes yield
identical results for binary operators. -/
theorem evalBinop_agree_of_no_overflow (ops : RealOps) (op : BinOp)
    (lhs rhs : NumericValue)
    (h : ∀ e, evalBinopChecked ops op lhs rhs ≠ .error e) :
    evalBinopChecked ops op lhs rhs = evalBinopSqlite ops op lhs rhs :=
  Proofs.Arithmetic.evalBinop_agree_of_no_overflow ops op lhs rhs h

/-- **Mode agreement on unary negation.** When negation does not error in checked mode,
checked and SQLite modes agree. -/
theorem evalNeg_agree_of_no_overflow (ops : RealOps) (v : NumericValue)
    (h : ∀ e, evalNegChecked ops v ≠ .error e) :
    evalNegChecked ops v = evalNegSqlite ops v :=
  Proofs.Arithmetic.evalNeg_agree_of_no_overflow ops v h

/-- **Full expression mode agreement.** When no intermediate on any evaluated path
errors in checked mode, `evalChecked` and `evalSqlite` produce the same `EvalResult`. -/
theorem eval_agree_of_noOverflow (ops : RealOps) (env : FunEnv) (expr : Expr)
    (h : expr.noOverflow ops env) :
    expr.evalChecked ops env = expr.evalSqlite ops env :=
  Proofs.Arithmetic.eval_agree_of_noOverflow ops env expr h

/-- The non-overflow predicate holds trivially for literals. -/
theorem noOverflow_lit (ops : RealOps) (env : FunEnv) (v : SqlValue) :
    (Expr.lit v).noOverflow ops env :=
  .lit v

/-- NULL propagation: both modes agree on expressions whose operands are all NULL. -/
theorem evalBinop_null_left (ops : RealOps) (op : BinOp) (rhs : NumericValue) :
    evalBinopChecked ops op .null rhs = .value .null ∧
    evalBinopSqlite ops op .null rhs = .value .null := by
  constructor <;> (cases rhs <;> cases op <;> rfl)

theorem evalBinop_null_right (ops : RealOps) (op : BinOp) (lhs : NumericValue) :
    evalBinopChecked ops op lhs .null = .value .null ∧
    evalBinopSqlite ops op lhs .null = .value .null := by
  constructor <;> (cases lhs <;> cases op <;> rfl)

/-- Division by zero is a distinguished error in checked mode. -/
theorem evalBinop_div_by_zero_checked (ops : RealOps) (a : Int64) :
    evalBinopChecked ops .div (.integer a) (.integer 0) = .error .divisionByZero :=
  Proofs.Arithmetic.evalBinop_div_by_zero_checked ops a

/-- Division by zero returns NULL in SQLite mode. -/
theorem evalBinop_div_by_zero_sqlite (ops : RealOps) (a : Int64) :
    evalBinopSqlite ops .div (.integer a) (.integer 0) = .value .null :=
  Proofs.Arithmetic.evalBinop_div_by_zero_sqlite ops a

/-- Missing functions are a distinguished error in both modes. -/
theorem eval_unknown_function (ops : RealOps) (env : FunEnv) (name : String) (args : List Expr)
    (h : env.lookup name args.length = none)
    (hargs : ∀ arg, arg ∈ args → ∃ v, arg.evalChecked ops env = .value v) :
    ∃ n, (Expr.call name args).evalChecked ops env = .error (.unknownFunction name n) :=
  Proofs.Arithmetic.eval_unknown_function ops env name args h hargs

end Silmaril.SQLite.Relational.Arithmetic
