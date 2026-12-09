module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.Owned.Defs

@[expose] public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.NestedPointerClient

def inner : NestedPointer := .owned 1 .integer

/-- End the borrow, move the recovered inner pointer out of its box, and
delete the two distinct allocations and the frame. -/
def cleanup : Expr :=
  .letIn .anon endLifetimeExpr <|
  .letIn (.named "recovered") (.read .na1 (.var "wrapper")) <|
  .letIn .anon (deleteExpr 1 (.var "wrapper")) <|
  .letIn .anon (deleteExpr 1 (.var "recovered")) <|
  .letIn .anon (deleteExpr 2 (.var "frame")) <|
  .letIn (.named "unit") (newExpr 0) <|
  .app (.var "return") [.var "unit"]

def useView (next : Expr) : BorrowKind → Expr
  | .unique =>
    .letIn (.named "replacement") (.lit (.int 42)) <|
    .letIn .anon (.write .na1 (.var "view") (.var "replacement")) next
  | .shared => .letIn (.named "value") (.read .na1 (.var "view")) next

/-- Store an actual owning pointer, borrow its wrapper, and load through
the borrow before using its returned inner view. -/
def allocateOperands (next : Expr) : Expr :=
  .letIn (.named "frame") (newExpr 2) <|
  .letIn (.named "data") (newExpr 1) <|
  .letIn (.named "initial") (.lit (.int 37)) <|
  .letIn .anon (.write .na1 (.var "data") (.var "initial")) <|
  .letIn (.named "wrapper") (newExpr 1) next

def body (kind : BorrowKind) : Expr :=
  allocateOperands <|
  .letIn .anon (.write .na1 (.var "wrapper") (.var "data")) <|
  .letIn .anon newLifetimeExpr <|
  .letIn (.named "view") (.read .na1 (.var "wrapper")) (useView cleanup kind)

/-- Recover the wrapper at the short lifetime, move out the original
unique reference, and then recover the data owner at its longer lifetime. -/
def cleanupUnique : Expr :=
  .letIn .anon endLifetimeExpr <|
  .letIn (.named "recovered") (.read .na1 (.var "wrapper")) <|
  .letIn .anon (deleteExpr 1 (.var "wrapper")) <|
  .letIn .anon endLifetimeExpr <|
  .letIn .anon (deleteExpr 1 (.var "data")) <|
  .letIn .anon (deleteExpr 2 (.var "frame")) <|
  .letIn (.named "unit") (newExpr 0) <|
  .app (.var "return") [.var "unit"]

/-- Store a registered unique reference, then load it through a wrapper
borrow at a distinct child lifetime. -/
def bodyUnique (kind : BorrowKind) : Expr :=
  allocateOperands <|
  .letIn .anon newLifetimeExpr <|
  .letIn .anon (.write .na1 (.var "wrapper") (.var "data")) <|
  .letIn .anon newLifetimeExpr <|
  .letIn (.named "view") (.read .na1 (.var "wrapper")) (useView cleanupUnique kind)

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.NestedPointerClient
