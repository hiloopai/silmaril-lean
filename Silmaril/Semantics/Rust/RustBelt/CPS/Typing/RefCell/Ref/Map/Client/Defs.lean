module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.RefCell.Ref.Map.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.RefCell.Ref.Acquire.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.RefCell.Ref.Drop.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.RefCell.Deref.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.RefCell.Acquire.Client.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.BeginLifetime.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Product.Owned.Defs

@[expose] public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.RefCell

open Iris Packed

variable {GF : BundledGFunctors} [TypeG GF]

noncomputable def refMapBoolPair : PackedType GF := packedProduct2 boolPacked boolPacked

def refMapProjectBody (ret env arg : Expr) : Expr :=
  .letIn .anon (deleteExpr 0 env)
    (.letIn (.named "base") (.read .na1 arg)
      (.letIn (.named "field") (productOffsetPath (.var "base") 1)
        (.letIn .anon (.write .na1 arg (.var "field")) (.app ret [arg]))))

def refMapProjectSecond : Value :=
  .recursive .anon [.named "return", .named "env", .named "arg"]
    (refMapProjectBody (.var "return") (.var "env") (.var "arg")) rfl

def refMapDropMapped (guard : Expr) : Expr :=
  .app refDrop.toExpr [optionDropDone.toExpr, guard]

def refMapCleanup (guard result : Expr) : Expr :=
  .letIn .anon (deleteExpr 1 result) (.letIn .anon endLifetimeExpr (refMapDropMapped guard))

def refMapDropAfterRead (guard result : Expr) : Expr :=
  .letIn (.named "ptr") (.read .na1 result)
    (.letIn .anon (.read .na1 (.var "ptr")) (refMapCleanup guard result))

def refMapDerefMapped (guard arg : Expr) : Expr :=
  .app refDeref.toExpr [.recursive .anon [.named "field"] (refMapDropAfterRead guard (.var "field")), arg]

def refMapBorrowMapped (guard : Expr) : Expr :=
  .letIn .anon newLifetimeExpr (.letIn (.named "r") (newExpr 1)
    (.letIn .anon (.write .na1 (.var "r") guard) (refMapDerefMapped guard (.var "r"))))

def refMapMappedCont : Value :=
  .recursive .anon [.named "mapped"] (refMapBorrowMapped (.var "mapped")) rfl

def refMapProjectGuard (guard : Expr) : Expr :=
  .letIn (.named "r") (newExpr 0)
    (.app (refMap refMapProjectSecond).toExpr [refMapMappedCont.toExpr, guard, .var "r"])

def refMapGuardCont : Value :=
  .recursive .anon [.named "guard"] (refMapProjectGuard (.var "guard")) rfl

def refMapOptionCont : Value :=
  .recursive .anon [.named "option"] (optionCaseGuard (some refMapGuardCont) (.var "option")) rfl

/-- Acquire a reader of a Boolean pair, map to its second field, dereference
the mapped guard, and release its reader loan with the real drop closure. -/
def refcellAcquireMapDerefDrop (x : Value) : Expr :=
  .app refcellTryBorrow.toExpr [refMapOptionCont.toExpr, x.toExpr]

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.RefCell
