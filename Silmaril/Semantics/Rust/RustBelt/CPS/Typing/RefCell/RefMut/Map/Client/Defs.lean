module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.RefCell.RefMut.Map.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.RefCell.Ref.Map.Client.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.RefCell.RefMut.Drop.Defs

@[expose] public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.RefCell

def refmutMapDropMapped (guard value : Expr) : Expr :=
  .app refmutDrop.toExpr [.recursive .anon [.anon] value, guard]

def refmutMapCleanup (guard result value : Expr) : Expr :=
  .letIn .anon (deleteExpr 1 result) (.letIn .anon endLifetimeExpr (refmutMapDropMapped guard value))

def refmutMapDropAfterWrite (guard result : Expr) : Expr :=
  .letIn (.named "ptr") (.read .na1 result)
    (.letIn .anon (.write .na1 (.var "ptr") (.lit (.int 1)))
      (.letIn (.named "written") (.read .na1 (.var "ptr")) (refmutMapCleanup guard result (.var "written"))))

def refmutMapDerefMapped (guard arg : Expr) : Expr :=
  .app refmutDerefMut.toExpr [.recursive .anon [.named "field"] (refmutMapDropAfterWrite guard (.var "field")), arg]

def refmutMapBorrowMapped (guard : Expr) : Expr :=
  .letIn .anon newLifetimeExpr (.letIn (.named "r") (newExpr 1)
    (.letIn .anon (.write .na1 (.var "r") guard) (refmutMapDerefMapped guard (.var "r"))))

def refmutMapMappedCont : Value :=
  .recursive .anon [.named "mapped"] (refmutMapBorrowMapped (.var "mapped")) rfl

def refmutMapProjectGuard (guard : Expr) : Expr :=
  .letIn (.named "r") (newExpr 0)
    (.app (refmutMap refMapProjectSecond).toExpr [refmutMapMappedCont.toExpr, guard, .var "r"])

def refmutMapGuardCont : Value :=
  .recursive .anon [.named "guard"] (refmutMapProjectGuard (.var "guard")) rfl

def refmutMapOptionCont : Value :=
  .recursive .anon [.named "option"] (optionCaseGuard (some refmutMapGuardCont) (.var "option")) rfl

/-- Acquire a writer of a Boolean pair, map to its second field, write true
through the mapped unique dereference, then drop the writer. -/
def refcellAcquireMapWriteDrop (x : Value) : Expr :=
  .app refcellTryBorrowMut.toExpr [refmutMapOptionCont.toExpr, x.toExpr]

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.RefCell
