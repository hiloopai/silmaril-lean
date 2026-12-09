module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.Owned.Defs

@[expose] public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.ScopedCallableClient

open Lifetime

/-- The local selection must be included in the surrounding lifetime. -/
def signature (outer : Lft) : RecursiveCallable 1 :=
  ⟨1, #v[outer], 1, .push .nil (.data .self), .data .self, [(.bound 1, .bound 0)]⟩

def identity : Expr :=
  .recursive .anon [.named "ret", .named "input"] (.app (.var "ret") [.var "input"])

def finish : Expr :=
  .letIn .anon (deleteExpr 1 (.var "result")) <|
  .letIn .anon endLifetimeExpr <|
  .letIn .anon (deleteExpr 2 (.var "frame")) <|
  .letIn (.named "unit") (newExpr 0) <|
  .app (.var "return") [.var "unit"]

/-- Load a recursive callable out of its box, then call it through the
loaded value with a separate boxed callable argument. -/
def body : Expr :=
  .letIn .anon newLifetimeExpr <|
  .letIn (.named "frame") (newExpr 2) <|
  .letIn (.named "callee") identity <|
  .letIn (.named "calleeBox") (newExpr 1) <|
  .letIn .anon (.write .na1 (.var "calleeBox") (.var "callee")) <|
  .letIn (.named "indirect") (.read .na1 (.var "calleeBox")) <|
  .letIn .anon (deleteExpr 1 (.var "calleeBox")) <|
  .letIn (.named "argument") identity <|
  .letIn (.named "argumentBox") (newExpr 1) <|
  .letIn .anon (.write .na1 (.var "argumentBox") (.var "argument")) <|
  Typing.letCall (.var "indirect") [.var "argumentBox"] (.named "result") finish

/-- The first argument is the recursive callable itself. The second
argument and result carry a unique view at the selected lifetime. -/
def mixedSignature (outer : Lft) : RecursiveCallable 2 :=
  let view : ScopedType 2 := .data (.unique (.bound 1) .integer)
  ⟨1, #v[outer], 1, .push (.push .nil (.data .self)) view, view, [(.bound 1, .bound 0)]⟩

def passView : Expr :=
  .letIn .anon (deleteExpr 1 (.var "selfBox")) (.app (.var "ret") [.var "viewBox"])

def mixedFunction : Expr :=
  .recursive .anon [.named "ret", .named "selfBox", .named "viewBox"] passView

def useView : Expr :=
  .letIn (.named "view") (.read .na1 (.var "result")) <|
  .letIn .anon (deleteExpr 1 (.var "result")) <|
  .letIn (.named "replacement") (.lit (.int 37)) <|
  .letIn .anon (.write .na1 (.var "view") (.var "replacement")) <|
  .letIn .anon endLifetimeExpr <|
  .letIn .anon (deleteExpr 1 (.var "owner")) <|
  .letIn .anon (deleteExpr 2 (.var "frame")) <|
  .letIn (.named "unit") (newExpr 0) <|
  .app (.var "return") [.var "unit"]

def mixedBody : Expr :=
  .letIn (.named "frame") (newExpr 2) <|
  .letIn (.named "owner") (newExpr 1) <|
  .letIn (.named "initial") (.lit (.int 11)) <|
  .letIn .anon (.write .na1 (.var "owner") (.var "initial")) <|
  .letIn .anon newLifetimeExpr <|
  .letIn (.named "receiver") mixedFunction <|
  .letIn (.named "payload") mixedFunction <|
  .letIn (.named "selfArg") (newExpr 1) <|
  .letIn .anon (.write .na1 (.var "selfArg") (.var "payload")) <|
  .letIn (.named "viewArg") (newExpr 1) <|
  .letIn .anon (.write .na1 (.var "viewArg") (.var "owner")) <|
  Typing.letCall (.var "receiver") [.var "selfArg", .var "viewArg"] (.named "result") useView

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.ScopedCallableClient
