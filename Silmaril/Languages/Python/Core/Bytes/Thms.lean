module

public import Silmaril.Languages.Python.Core.Bytes.Defs

public section
namespace Silmaril.Languages.Python.Core.Bytes

theorem chain_stop {left : List UInt8} {op : Comparison} {right : Expr}
    (rest : List (Comparison × Expr)) (test : op.test left right.eval = false) :
    chain left ((op, right) :: rest) = false := by simp [chain, test]

theorem chain_continue {left : List UInt8} {op : Comparison} {right : Expr}
    (rest : List (Comparison × Expr)) (test : op.test left right.eval = true) :
    chain left ((op, right) :: rest) = chain right.eval rest := by simp [chain, test]

end Silmaril.Languages.Python.Core.Bytes
