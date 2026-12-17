module

import Silmaril.Semantics.SQLite.Relational.Arithmetic.Thms

/-! Consumer checks for the SQLite arithmetic expression public API. -/

open Silmaril.SQLite.Relational.Arithmetic

#check NumericValue
#check NumericValue.ofSql
#check NumericValue.toSql
#check ArithError
#check EvalResult
#check BinOp
#check RealOps
#check FunSig
#check FunImpl
#check FunEnv
#check FunEnv.empty
#check Expr
#check evalBinopRealReal
#check evalBinopChecked
#check evalBinopSqlite
#check evalNegChecked
#check evalNegSqlite
#check Expr.evalChecked
#check Expr.evalSqlite
#check Expr.inductionOn
#check Expr.noOverflow

-- Theorems
#check eval_agree_of_noOverflow
#check evalBinop_agree_of_no_overflow
#check evalNeg_agree_of_no_overflow
#check evalBinop_div_by_zero_checked
#check evalBinop_div_by_zero_sqlite
#check evalBinop_null_left
#check evalBinop_null_right
#check eval_unknown_function
#check noOverflow_lit
