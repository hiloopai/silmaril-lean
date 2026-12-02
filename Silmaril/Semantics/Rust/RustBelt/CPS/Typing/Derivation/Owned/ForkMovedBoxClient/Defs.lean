module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.Owned.ForkClient.Defs

@[expose] public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.ForkMovedBoxClient

open CaptureClient (flagType finishCode)

/-- The worker calls the transferred function on the transferred box.
The callee moves the contents and frees their original allocation. -/
def workerCall (fn arg : Expr) : Expr :=
  Typing.letCall fn [arg] (.named "out") (.app (.var "childReturn") [.var "out"])

def forkThen (fn arg tail : Expr) : Expr :=
  .letIn .anon (.fork (forkChild "childReturn" flagType.width (workerCall fn arg))) tail

def prepareBox (fn tail : Expr) : Expr :=
  .letIn (.named "sent") (newExpr 1) <|
  .letIn .anon (sumUnitExpr 0 (.var "sent")) (forkThen fn (.var "sent") tail)

def body : Expr :=
  .letIn (.named "run") finishCode <|
  .letIn (.named "flag") (newExpr 2) <|
  prepareBox (.var "run") ForkClient.parent

def movedWorker (sent : Operational.Location) : Expr :=
  forkChild "childReturn" flagType.width (workerCall finishCode (.lit (.loc sent)))

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.ForkMovedBoxClient
