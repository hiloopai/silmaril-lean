module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.Owned.Defs

@[expose] public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.LifetimeTransportClient

open Lifetime

/-- The unique input, its blocked allocation owner, and a separate frame. -/
def transferSlots (κ : Lft) : Vector Slot 3 :=
  #v[.unique κ .integer, .blockedBox κ .integer, .whole (.uninit 2)]

def receive : Expr :=
  .letIn (.named "loaded") (.read .na1 (.var "view")) <|
  .letIn .anon endLifetimeExpr <|
  .letIn .anon (deleteExpr 1 (.var "owner")) <|
  .letIn .anon (deleteExpr 2 (.var "spare")) <|
  .letIn (.named "unit") (newExpr 0) <|
  .app (.var "return") [.var "unit"]

/-- Equalize the second lifetime, then pass a unique view and its blocked
owner to the same lexical continuation at the parent lifetime. -/
def body : Expr :=
  .letIn (.named "frame") (newExpr 2) <|
  .letIn (.named "box") (newExpr 1) <|
  .letIn (.named "value") (.lit (.int 37)) <|
  .letIn .anon (.write .na1 (.var "box") (.var "value")) <|
  .letIn .anon newLifetimeExpr <|
  .letIn .anon newLifetimeExpr <|
  .letCont (.named "accept") [.named "view", .named "owner", .named "spare"] receive
    (.app (.var "accept") [.var "box", .var "box", .var "frame"])

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.LifetimeTransportClient
