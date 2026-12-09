module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.Owned.Defs

@[expose] public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.RawCallClient

open Lifetime

def resultLayout : Layout := .product [.unit, .integer]

def scheme (outer : Lft) : FunctionScheme 2 :=
  SignatureScheme.forLifetimes (m := 1) ⟨#v[.owned .integer, .owned (.sum [.unit])], .owned .integer, [(.bound 0, .fixed outer)]⟩

def functionBody : Expr :=
  .letIn .anon (deleteExpr 1 (.var "tag")) (.app (.var "calleeReturn") [.var "number"])

def receive : Expr :=
  .letIn .anon (deleteExpr 2 (.var "frame")) <|
  .letIn .anon (deleteExpr 1 (.var "answer")) <|
  .letIn .anon endLifetimeExpr <|
  .letIn (.named "unit") (newExpr 0) <|
  .app (.var "return") [.var "unit"]

/-- The target is in scope before either argument or the callee is
created. The call supplies the frame that its continuation consumes. -/
def body : Expr :=
  .letIn (.named "frame") (newExpr 2) <|
  .letIn .anon newLifetimeExpr <|
  .letCont (.named "dispose") [.named "answer"] receive <|
  .letIn (.named "callee")
    (.recursive .anon [.named "calleeReturn", .named "number", .named "tag"] functionBody) <|
  .letIn (.named "arg") (newExpr 1) <|
  .letIn (.named "initial") (.lit (.int 23)) <|
  .letIn .anon (.write .na1 (.var "arg") (.var "initial")) <|
  .letIn (.named "tagArg") (newExpr 1) <|
  .letIn .anon (sumUnitExpr 0 (.var "tagArg")) <|
  Typing.callTo (.var "callee") [.var "arg", .var "tagArg"] (.var "dispose")

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.RawCallClient
