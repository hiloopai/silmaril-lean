module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.Owned.Defs

@[expose] public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.SharedCopyClient

def variants : List Layout := [.unit, .sum [.unit]]
def tagged : Layout := .sum variants

def cleanup : Expr :=
  .letIn .anon (deleteExpr 2 (.var "second")) <|
  .letIn .anon (deleteExpr 2 (.var "first")) <|
  .letIn .anon endLifetimeExpr <|
  .letIn .anon endLifetimeExpr <|
  .letIn .anon (deleteExpr 2 (.var "owner")) <|
  .letIn .anon (deleteExpr 3 (.var "frame")) <|
  .letIn (.named "unit") (newExpr 0) <|
  .app (.var "return") [.var "unit"]

/-- Copy the same two-cell allocation through its two shared paths.
The tag selects the zero-width variant, leaving one cell of padding. -/
def copyTwice : Expr :=
  .letIn (.named "alias") (.var "owner") <|
  .letIn .anon (memcpyExpr (.var "first") (.lit (.int 2)) (.var "owner")) <|
  .letIn .anon (memcpyExpr (.var "second") (.lit (.int 2)) (.var "alias")) cleanup

def body : Expr :=
  .letIn (.named "frame") (newExpr 3) <|
  .letIn (.named "owner") (newExpr 2) <|
  .letIn .anon (sumUnitExpr 0 (.var "owner")) <|
  .letIn (.named "first") (newExpr 2) <|
  .letIn (.named "second") (newExpr 2) <|
  .letIn .anon newLifetimeExpr <|
  .letIn .anon newLifetimeExpr copyTwice

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.SharedCopyClient
