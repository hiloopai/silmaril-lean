module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.RefCell.Owned.Defs

@[expose] public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.RefCell

def refcellUnitDone (r : Expr) : Expr :=
  .letIn .anon (deleteExpr 0 r) (.lit (.int 0))

def refcellBoolDone (r : Expr) : Expr :=
  .letIn (.named "flag") (.read .na1 r) (.letIn .anon (deleteExpr 1 r) (.var "flag"))

private theorem closed_value_at (v : Value) (scope : List String) :
    v.toExpr.isClosed scope = true :=
  closed_weaken _ v.closed (larger := scope) (by simp)

def refcellUnitReturn : Value :=
  .recursive .anon [.named "result"] (refcellUnitDone (.var "result")) (by
    simp [refcellUnitDone, deleteExpr, Expr.letIn, Expr.Closed, Expr.isClosed, Expr.areClosed,
      Binder.names, Binder.name?, List.filterMap, closed_value_at])

def refcellBoolReturn : Value :=
  .recursive .anon [.named "result"] (refcellBoolDone (.var "result")) (by
    simp [refcellBoolDone, deleteExpr, Expr.letIn, Expr.Closed, Expr.isClosed, Expr.areClosed,
      Binder.names, Binder.name?, List.filterMap, closed_value_at])

def refcellOwnedClientCall (n : Nat) (k : Value) (x : Expr) : Expr :=
  .app (refcellNew n).toExpr [(refcellRoundtripCont n k).toExpr, x]

/-- The zero-width client allocates a unit, runs both library closures, and
deletes the returned unit wrapper. -/
def refcellUnitClient : Expr :=
  .letIn (.named "r") (newExpr 0) (refcellOwnedClientCall 0 refcellUnitReturn (.var "r"))

/-- The positive-width client initializes a Boolean, runs both library
closures, then reads and frees the recovered box. -/
def refcellBoolClient : Expr :=
  .letIn (.named "r") (newExpr 1)
    (.letIn .anon (.write .na1 (.var "r") (.lit (.int 1)))
      (refcellOwnedClientCall 1 refcellBoolReturn (.var "r")))

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.RefCell
