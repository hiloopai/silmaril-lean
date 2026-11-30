module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.RefCell.Ref.Clone.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.RefCell.Ref.Acquire.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.RefCell.Ref.Drop.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.RefCell.Acquire.Client.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.BeginLifetime.Defs

@[expose] public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.RefCell

def refCloneDropOriginal (orig : Expr) : Expr :=
  .app refDrop.toExpr [optionDropDone.toExpr, orig]

def refCloneDropBoth (orig copy : Expr) : Expr :=
  .app refDrop.toExpr [.recursive .anon [.anon] (refCloneDropOriginal orig), copy]

def refCloneEnd (orig copy : Expr) : Expr :=
  .letIn .anon endLifetimeExpr (refCloneDropBoth orig copy)

def refCloneCall (orig arg : Expr) : Expr :=
  .app refClone.toExpr [.recursive .anon [.named "clone"] (refCloneEnd orig (.var "clone")), arg]

def refCloneBox (orig : Expr) : Expr :=
  .letIn (.named "r") (newExpr 1)
    (.letIn .anon (.write .na1 (.var "r") orig) (refCloneCall orig (.var "r")))

def refCloneStart (orig : Expr) : Expr :=
  .letIn .anon newLifetimeExpr (refCloneBox orig)

def refCloneGuardCont : Value :=
  .recursive .anon [.named "guard"] (refCloneStart (.var "guard")) rfl

def refCloneOptionCont : Value :=
  .recursive .anon [.named "option"] (optionCaseGuard (some refCloneGuardCont) (.var "option")) rfl

/-- Run the actual reader acquire closure and case on its result. On Some,
borrow the acquired guard, clone it, end the temporary loan, and drop both. -/
def refcellAcquireCloneDrop (x : Value) : Expr :=
  .app refcellTryBorrow.toExpr [refCloneOptionCont.toExpr, x.toExpr]

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.RefCell
