module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.RefCell.Packed.Thms
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Product.Owned.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Operational.Iris.Memcpy.Defs

/-!
The owned RefCell lifecycle uses the physical layouts in
[`refcell_code.v:14–81`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/lib/refcell/refcell_code.v#L14-81)
(SHA-256 `5417678cc9c758527a954bbfe45c5beb694543fd4cd5b7adbee452ff93d08e60`).
-/

@[expose] public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.RefCell

open Iris Iris.OFE Packed
open scoped PosCommMonoidLike

def refcellOwnedReturn (size : Nat) (ret x r : Expr) : Expr :=
  .letIn .anon (deleteExpr size x) (.app ret [r])

def refcellNewInitialize (n : Nat) (ret x r : Expr) : Expr :=
  .letIn .anon (.write .na1 (productOffsetPath r 0) (.lit (.int 0)))
    (.letIn .anon (memcpyExpr (productOffsetPath r 1) (.lit (.int n)) x)
      (refcellOwnedReturn n ret x r))

def refcellIntoInnerCopy (n : Nat) (ret x r : Expr) : Expr :=
  .letIn .anon (memcpyExpr r (.lit (.int n)) (productOffsetPath x 1))
    (refcellOwnedReturn (n + 1) ret x r)

def refcellNewBody (n : Nat) (ret x : Expr) : Expr :=
  .letIn (.named "r") (newExpr ((n + 1 : Nat) : Int)) (refcellNewInitialize n ret x (.var "r"))

def refcellIntoInnerBody (n : Nat) (ret x : Expr) : Expr :=
  .letIn (.named "r") (newExpr n) (refcellIntoInnerCopy n ret x (.var "r"))

private theorem closed_value_at (v : Value) (scope : List String) :
    v.toExpr.isClosed scope = true :=
  closed_weaken _ v.closed (larger := scope) (by simp)

def refcellNew (n : Nat) : Value :=
  .recursive .anon [.named "return", .named "x"] (refcellNewBody n (.var "return") (.var "x")) (by
    simp [refcellNewBody, refcellNewInitialize, refcellOwnedReturn, newExpr, deleteExpr, memcpyExpr,
      productOffsetPath, Expr.letIn, Expr.Closed, Expr.isClosed, Expr.areClosed, Binder.names,
      Binder.name?, List.filterMap, closed_value_at])

def refcellIntoInner (n : Nat) : Value :=
  .recursive .anon [.named "return", .named "x"] (refcellIntoInnerBody n (.var "return") (.var "x")) (by
    simp [refcellIntoInnerBody, refcellIntoInnerCopy, refcellOwnedReturn, newExpr, deleteExpr, memcpyExpr,
      productOffsetPath, Expr.letIn, Expr.Closed, Expr.isClosed, Expr.areClosed, Binder.names,
      Binder.name?, List.filterMap, closed_value_at])

variable {GF : BundledGFunctors} [TypeG GF] [ElemG GF (constOF RefCellGhost)]

noncomputable def refcellNewParams (ty : PackedType GF) (wf : TyWf ty) : FunctionParams GF 1 :=
  cellUnaryParams ty (refcellType ty) wf (refcellWf ty wf)

noncomputable def refcellIntoInnerParams (ty : PackedType GF) (wf : TyWf ty) : FunctionParams GF 1 :=
  cellUnaryParams (refcellType ty) ty (refcellWf ty wf) wf

/-- Client continuation calling the frozen consuming operation on the
constructed RefCell, forwarding the recovered payload box to the caller. -/
def refcellRoundtripCont (n : Nat) (k : Value) : Value :=
  .recursive .anon [.named "cell"]
    (.app (refcellIntoInner n).toExpr [k.toExpr, .var "cell"]) (by
      have kclosed : k.toExpr.isClosed ["cell"] = true :=
        closed_weaken _ k.closed (larger := ["cell"]) (by simp)
      have innerClosed : (refcellIntoInner n).toExpr.isClosed ["cell"] = true :=
        closed_weaken _ (refcellIntoInner n).closed (larger := ["cell"]) (by simp)
      simp [Expr.Closed, Expr.isClosed, Expr.areClosed, Binder.names, Binder.name?, List.filterMap, kclosed, innerClosed])

def refcellRoundtrip (n : Nat) (k x : Value) : Expr :=
  .app (refcellNew n).toExpr [(refcellRoundtripCont n k).toExpr, x.toExpr]

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.RefCell
