module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.Owned.Defs

@[expose] public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.PrimitiveClient

def finish : Expr :=
  .letIn (.named "unit") (newExpr 0) (.app (.var "return") [.var "unit"])

def whenTrue : Expr :=
  .letIn (.named "cell") (newExpr 1) <|
  .letIn .anon (.write .na1 (.var "cell") (.var "flag")) <|
  .letIn .anon (deleteExpr 1 (.var "cell")) finish

/-- The signed computation `((-5 + 7) - 6) ≤ -3` selects the branch that
writes the computed Boolean into a fresh cell and then frees the cell. -/
def body : Expr :=
  .letIn (.named "a") (.lit (.int (-5))) <|
  .letIn (.named "b") (.lit (.int 7)) <|
  .letIn (.named "sum") (.binOp .plus (.var "a") (.var "b")) <|
  .letIn (.named "delta") (.lit (.int 6)) <|
  .letIn (.named "difference") (.binOp .minus (.var "sum") (.var "delta")) <|
  .letIn (.named "bound") (.lit (.int (-3))) <|
  .letIn (.named "flag") (.binOp .le (.var "difference") (.var "bound")) <|
  .case (.var "flag") [finish, whenTrue]

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.PrimitiveClient
