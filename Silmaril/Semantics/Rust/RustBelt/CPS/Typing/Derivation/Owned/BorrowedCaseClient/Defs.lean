module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.Owned.Defs

@[expose] public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.BorrowedCaseClient

def tagged : Layout := .sum [.unit]
def fields : List Layout := [.unit, tagged]
def variants : List Layout := [.product fields, .unit]
def outer : Layout := .sum variants

def cleanup : Expr :=
  .letIn .anon endLifetimeExpr <|
  .letIn .anon endLifetimeExpr <|
  .letIn .anon (deleteExpr 2 (.var "owner")) <|
  .letIn .anon (deleteExpr 3 (.var "frame")) <|
  .letIn (.named "unit") (newExpr 0) <|
  .app (.var "return") [.var "unit"]

def inspectPayload : Expr :=
  .case (.read .na1 (productOffsetPath (sumPayloadPath (.var "owner")) 0)) [cleanup]

/-- The first arm receives the product payload. Its one-cell field shares
the offset of the leading zero-width field, one cell past the outer tag. -/
def inspect : Expr :=
  .case (.read .na1 (.var "owner")) [inspectPayload, cleanup]

def body : Expr :=
  .letIn (.named "frame") (newExpr 3) <|
  .letIn (.named "source") (newExpr 1) <|
  .letIn .anon (sumUnitExpr 0 (.var "source")) <|
  .letIn (.named "owner") (newExpr 2) <|
  .letIn .anon (sumMemcpyExpr 0 1 (.var "owner") (.var "source")) <|
  .letIn .anon (deleteExpr 1 (.var "source")) <|
  .letIn .anon newLifetimeExpr <|
  .letIn .anon newLifetimeExpr inspect

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.BorrowedCaseClient
