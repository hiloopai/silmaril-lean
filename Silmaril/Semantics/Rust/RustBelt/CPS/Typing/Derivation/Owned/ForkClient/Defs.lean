module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.Owned.CaptureClient.Defs

@[expose] public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.ForkClient

open CaptureClient (flagType withRecursiveCapture recursiveBody finishCode)

/-- The child creates its own argument and calls the transferred closure.
The child-local return deletes the result of that call. -/
def worker : Expr :=
  .letIn (.named "start") (newExpr 1) <|
  .letIn .anon (sumUnitExpr 1 (.var "start")) <|
  Typing.letCall (.var "run") [.var "start"] (.named "out")
    (.app (.var "childReturn") [.var "out"])

def parent : Expr :=
  .letIn .anon (deleteExpr 2 (.var "flag")) <|
  .letIn (.named "unit") (newExpr 0) <|
  .app (.var "return") [.var "unit"]

def body : Expr :=
  withRecursiveCapture <|
  .letIn .anon (.fork (forkChild "childReturn" flagType.width worker)) parent

/-- The closure actually installed by the capture prefix. -/
def sentFunction : Value :=
  .recursive (.named "self") [.named "calleeReturn", .named "flag"]
    (recursiveBody.subst "finish" finishCode) rfl

def spawnedWorker : Expr :=
  forkChild "childReturn" flagType.width (worker.subst "run" sentFunction.toExpr)

def parentAt (l : Operational.Location) : Expr :=
  (parent.subst "return" exitCont.toExpr).subst "flag" (.lit (.loc l))

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.ForkClient
