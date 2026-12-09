module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.Owned.Defs

@[expose] public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.AccessClient

def variants : List Layout := [.unit, .unit]
def tagged : Layout := .sum variants

def cleanup : Expr :=
  .letIn .anon (deleteExpr 1 (.var "dest")) <|
  .letIn .anon endLifetimeExpr <|
  .letIn .anon (deleteExpr 1 (.var "donor")) <|
  .letIn .anon (deleteExpr 1 (.var "target")) <|
  .letIn (.named "unit") (newExpr 0) <|
  .app (.var "return") [.var "unit"]

/-- Copy the donor's tag, write it through the registered unique view, and
read that same view into an independently allocated destination. -/
def access : Expr :=
  .letIn (.named "item") (.read .na1 (.var "donor")) <|
  .letIn .anon (.write .na1 (.var "target") (.var "item")) <|
  .letIn .anon (memcpyExpr (.var "dest") (.lit (.int 1)) (.var "target")) cleanup

def body : Expr :=
  .letIn (.named "target") (newExpr 1) <|
  .letIn .anon (sumUnitExpr 0 (.var "target")) <|
  .letIn (.named "donor") (newExpr 1) <|
  .letIn .anon (sumUnitExpr 1 (.var "donor")) <|
  .letIn (.named "dest") (newExpr 1) <|
  .letIn .anon newLifetimeExpr access

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.AccessClient
