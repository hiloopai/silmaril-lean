module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.Owned.Defs

@[expose] public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation

/-- Initialize a tagged unit and pass its one-cell box to a local continuation.
The enclosing body frees the unrelated frame before the jump. The continuation
deletes its argument and returns a boxed unit through the captured return value. -/
def localJumpBody : Expr :=
  .letIn (.named "frame") (newExpr 2) <|
  .letIn (.named "source") (newExpr 1) <|
  .letIn .anon (sumUnitExpr 0 (.var "source")) <|
  .letCont (.named "consume") [.named "arg"]
    (.letIn .anon (deleteExpr 1 (.var "arg")) <|
      .letIn (.named "result") (newExpr 0) <|
      .app (.var "return") [.var "result"])
    (.letIn .anon (deleteExpr 2 (.var "frame")) <|
      .letIn (.named "passed") (.var "source") <|
      .app (.var "consume") [.var "passed"])

/-- Pass two differently sized allocations in call order. The continuation
deletes the second input first, then the first, and uses its captured return. -/
def twoArgumentJumpBody : Expr :=
  .letIn (.named "source") (newExpr 1) <|
  .letIn .anon (sumUnitExpr 0 (.var "source")) <|
  .letIn (.named "wide") (newExpr 2) <|
  .letCont (.named "consume") [.named "smallArg", .named "wideArg"]
    (.letIn .anon (deleteExpr 2 (.var "wideArg")) <|
      .letIn .anon (deleteExpr 1 (.var "smallArg")) <|
      .letIn (.named "result") (newExpr 0) <|
      .app (.var "return") [.var "result"])
    (.app (.var "consume") [.var "source", .var "wide"])

/-- A nullary local continuation receives an empty type context. -/
def zeroArgumentJumpBody : Expr :=
  .letCont (.named "finish") []
    (.letIn (.named "result") (newExpr 0) <|
      .app (.var "return") [.var "result"])
    (.app (.var "finish") [])

/-- The relay captures the earlier disposer. Two owned allocations pass
through the relay to the disposer, which releases both before exiting. -/
def lexicalJumpBody : Expr :=
  .letCont (.named "dispose") [.named "smallArg", .named "wideArg"]
    (.letIn .anon (deleteExpr 2 (.var "wideArg")) <|
      .letIn .anon (deleteExpr 1 (.var "smallArg")) <|
      .letIn (.named "result") (newExpr 0) <|
      .app (.var "return") [.var "result"]) <|
  .letCont (.named "relay") [.named "first", .named "second"]
    (.app (.var "dispose") [.var "first", .var "second"]) <|
  .letIn (.named "small") (newExpr 1) <|
  .letIn .anon (sumUnitExpr 0 (.var "small")) <|
  .letIn (.named "wide") (newExpr 2) <|
  .app (.var "relay") [.var "small", .var "wide"]

/-- Replace the control box with a tag-1 box and jump with the same data owner. -/
def recursiveJumpRetry : Expr :=
  .letIn .anon (deleteExpr 1 (.var "flag")) <|
  .letIn (.named "ready") (newExpr 1) <|
  .letIn .anon (sumUnitExpr 1 (.var "ready")) <|
  .app (.var "loop") [.var "data", .var "ready"]

/-- Release both owners on tag 1 and return boxed unit. -/
def recursiveJumpExit : Expr :=
  .letIn .anon (deleteExpr 1 (.var "flag")) <|
  .letIn .anon (deleteExpr 2 (.var "data")) <|
  .letIn (.named "result") (newExpr 0) <|
  .app (.var "return") [.var "result"]

/-- Enter the recursive continuation with a tag-0 control box and a two-cell
allocation. The retry threads that allocation to the cleanup arm. -/
def recursiveJumpBody : Expr :=
  .letCont (.named "loop") [.named "data", .named "flag"]
    (.case (.read .na1 (.var "flag")) [recursiveJumpRetry, recursiveJumpExit]) <|
  .letIn (.named "saved") (newExpr 2) <|
  .letIn (.named "start") (newExpr 1) <|
  .letIn .anon (sumUnitExpr 0 (.var "start")) <|
  .app (.var "loop") [.var "saved", .var "start"]

/-- Begin a child lifetime and forward a two-cell box through a relay
to the earlier disposer. The disposer ends the child before freeing the box. -/
def lifetimeRelayBody : Expr :=
  .letIn .anon newLifetimeExpr <|
  .letCont (.named "dispose") [.named "arg"]
    (.letIn .anon endLifetimeExpr <|
      .letIn .anon (deleteExpr 2 (.var "arg")) <|
      .letIn (.named "result") (newExpr 0) <|
      .app (.var "return") [.var "result"]) <|
  .letCont (.named "relay") [.named "forward"]
    (.app (.var "dispose") [.var "forward"]) <|
  .letIn (.named "box") (newExpr 2) <|
  .app (.var "relay") [.var "box"]

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation
