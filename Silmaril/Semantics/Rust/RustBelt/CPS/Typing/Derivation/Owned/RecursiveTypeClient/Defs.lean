module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.Owned.Defs

@[expose] public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.RecursiveTypeClient

def listBody : RecursiveBody := .sum [.unit, .owned 2 .self]

theorem list_guarded : listBody.Guarded := .sum (.cons .unit (.cons (.owned 2 .self) .nil))

def listType : CoreType := .recursive listBody list_guarded
def listUnfolded : CoreType := unfoldBody listType listBody
def stored : NestedPointer := .ownedType 2 listType

def finish : Expr :=
  .letIn .anon endLifetimeExpr <|
  .letIn (.named "recovered") (.read .na1 (.var "wrapper")) <|
  .letIn .anon (deleteExpr 2 (.var "recovered")) <|
  .letIn .anon (deleteExpr 1 (.var "wrapper")) <|
  .letIn .anon (deleteExpr 3 (.var "frame")) <|
  .letIn (.named "result") (newExpr 0) <|
  .app (.var "return") [.var "result"]

/-- Construct the base variant of the list, place the folded owner
inside a wrapper, and load a shared view before recovering the owner. -/
def body : Expr :=
  .letIn (.named "frame") (newExpr 3) <|
  .letIn (.named "node") (newExpr 2) <|
  .letIn .anon (sumUnitExpr 0 (.var "node")) <|
  .letIn (.named "wrapper") (newExpr 1) <|
  .letIn .anon (.write .na1 (.var "wrapper") (.var "node")) <|
  .letIn .anon newLifetimeExpr <|
  .letIn (.named "view") (.read .na1 (.var "wrapper")) finish

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.RecursiveTypeClient
