module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.RefCell.Deref.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.RefCell.Acquire.Client.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.BeginLifetime.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.EndLifetime.Defs

@[expose] public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.RefCell

def guardDerefDrop (g : Expr) : Expr :=
  .app refmutDrop.toExpr [optionDropDone.toExpr, g]

def guardDerefEnd (g : Expr) : Expr :=
  .letIn .anon endLifetimeExpr (guardDerefDrop g)

def guardDerefResult (g r : Expr) : Expr :=
  .letIn .anon (deleteExpr 1 r) (guardDerefEnd g)

def guardDerefJump (g arg : Expr) : Expr :=
  .app refmutDerefMut.toExpr [.recursive .anon [.named "result"] (guardDerefResult g (.var "result")), arg]

def guardDerefBox (g : Expr) : Expr :=
  .letIn (.named "r") (newExpr 1)
    (.letIn .anon (.write .na1 (.var "r") g) (guardDerefJump g (.var "r")))

def guardDerefHandler : Value :=
  .recursive .anon [.named "guard"] (.letIn .anon newLifetimeExpr (guardDerefBox (.var "guard"))) rfl

def guardDerefOption : Value :=
  .recursive .anon [.named "option"] (optionCaseGuard (some guardDerefHandler) (.var "option")) rfl

/-- The successful acquisition branch registers a shorter borrow of the
real guard. It calls the frozen dereference closure, disposes of its
result box, ends the shorter lifetime, and drops the recovered guard. -/
def refcellAcquireDerefEndDrop (x : Value) : Expr :=
  .app refcellTryBorrowMut.toExpr [guardDerefOption.toExpr, x.toExpr]

open Iris Iris.BI Lifetime
local bi (IProp GF)

noncomputable def guardDerefPost {GF : BundledGFunctors} [TypeG GF]
    (β : Lft) (tid : NaInvPoolName) (v : Value) : IProp GF :=
  iprop(⌜v = .lit (.int 0) ∨ v = .lit (.int 1)⌝ ∗
    NonAtomicInvariant.own tid ⊤ ∗ localCtx [(β, [])])

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.RefCell
