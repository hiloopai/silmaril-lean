module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.RefCell.Acquire.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.RefCell.RefMut.Drop.Defs

@[expose] public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.RefCell

def optionDropDone : Value := .recursive .anon [.anon] (.lit (.int 1)) rfl

def optionDropNone (option : Expr) : Expr :=
  .letIn .anon (deleteExpr 3 option) (.lit (.int 0))

def optionGuardCall (onGuard : Option Value) (guard : Expr) : Expr :=
  match onGuard with
  | some k => .app k.toExpr [guard]
  | none => .app refmutDrop.toExpr [optionDropDone.toExpr, guard]

def optionWithGuard (onGuard : Option Value) (option guard : Expr) : Expr :=
  .letIn .anon (deleteExpr 3 option) (optionGuardCall onGuard guard)

def optionCopyGuard (onGuard : Option Value) (option guard payload : Expr) : Expr :=
  .letIn .anon (memcpyExpr guard (.lit (.int 2)) payload) (optionWithGuard onGuard option guard)

def optionSomeGuard (onGuard : Option Value) (option : Expr) : Expr :=
  .letIn (.named "r") (newExpr 2)
    (.letIn (.named "payload") (sumPayloadPath option)
      (optionCopyGuard onGuard option (.var "r") (.var "payload")))

def optionCaseGuard (onGuard : Option Value) (option : Expr) : Expr :=
  .case (.read .na1 option) [optionDropNone option, optionSomeGuard onGuard option]

def optionDropGuard := optionWithGuard none

def optionDropCopy := optionCopyGuard none

def optionDropSome := optionSomeGuard none

def optionDropCase := optionCaseGuard none

def optionDropCont : Value :=
  .recursive .anon [.named "option"] (optionDropCase (.var "option")) rfl

/-- The Some branch moves the guard to a separate box before freeing the
original Option block and passing the guard to the actual drop closure. -/
def refcellAcquireCaseDrop (x : Value) : Expr :=
  .app refcellTryBorrowMut.toExpr [optionDropCont.toExpr, x.toExpr]

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.RefCell
