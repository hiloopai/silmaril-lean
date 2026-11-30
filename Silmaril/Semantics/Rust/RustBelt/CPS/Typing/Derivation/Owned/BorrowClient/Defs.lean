module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.Owned.Defs

@[expose] public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation

/-- End the borrow, then free the recovered box and the separate allocation. -/
def borrowedBoxCleanupAt (owner frame : Expr) : Expr :=
  .letIn .anon endLifetimeExpr <|
  .letIn .anon (deleteExpr 1 owner) <|
  .letIn .anon (deleteExpr 2 frame) <|
  .letIn (.named "result") (newExpr 0) <|
  .app (.var "return") [.var "result"]

def borrowedBoxCleanup : Expr :=
  borrowedBoxCleanupAt (.var "owner") (.var "frame")

/-- Initialize the box before borrowing it, then read its tag through the
unique reference. The separate two-cell allocation frames the loan. -/
def borrowedBoxBody : Expr :=
  .letIn (.named "owner") (newExpr 1) <|
  .letIn .anon (sumUnitExpr 0 (.var "owner")) <|
  .letIn (.named "frame") (newExpr 2) <|
  .letIn .anon newLifetimeExpr <|
  .case (.read .na1 (.var "owner")) [borrowedBoxCleanup]

/-- The caller supplies one pointer in two argument positions, with its
unique view and blocked original in separate slots. The relay sends them
to the earlier disposer in its declared order, with the frame. -/
def blockedJumpBody : Expr :=
  .letIn (.named "owner") (newExpr 1) <|
  .letIn .anon (sumUnitExpr 0 (.var "owner")) <|
  .letIn (.named "frame") (newExpr 2) <|
  .letIn .anon newLifetimeExpr <|
  .letCont (.named "dispose") [.named "original", .named "view", .named "keep"]
    (.case (.read .na1 (.var "view")) [borrowedBoxCleanupAt (.var "original") (.var "keep")]) <|
  .letCont (.named "relay") [.named "first", .named "saved", .named "spare"]
    (.app (.var "dispose") [.var "saved", .var "first", .var "spare"]) <|
  .app (.var "relay") [.var "owner", .var "owner", .var "frame"]

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation
