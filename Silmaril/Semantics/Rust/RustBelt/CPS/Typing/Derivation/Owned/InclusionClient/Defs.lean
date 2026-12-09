module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.Owned.Defs

@[expose] public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.InclusionClient

def sourceVariants : List Layout := [.integer, .unit]
def targetVariants : List Layout := [.product [.unit, .integer], .unit]
def sourceLayout : Layout := .sum sourceVariants
def targetLayout : Layout := .sum targetVariants

/-- Use the shortened shared view to copy the converted sum, then recover
and delete the unconverted original allocation. -/
def copyAndFree : Expr :=
  .letIn .anon (memcpyExpr (.var "destination") (.lit (.int 2)) (.var "owner")) <|
  .letIn .anon (deleteExpr 2 (.var "destination")) <|
  .letIn .anon endLifetimeExpr <|
  .letIn .anon endLifetimeExpr <|
  .letIn .anon (deleteExpr 2 (.var "owner")) <|
  .letIn .anon (deleteExpr 3 (.var "frame")) <|
  .letIn (.named "unit") (newExpr 0) <|
  .app (.var "return") [.var "unit"]

def body : Expr :=
  .letIn (.named "frame") (newExpr 3) <|
  .letIn (.named "owner") (newExpr 2) <|
  .letIn (.named "payload") (.lit (.int 37)) <|
  .letIn .anon (sumAssignExpr 0 (.var "owner") (.var "payload")) <|
  .letIn (.named "destination") (newExpr 2) <|
  .letIn .anon newLifetimeExpr <|
  .letIn .anon newLifetimeExpr copyAndFree

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.InclusionClient
