module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.RefCell.Ref.Thms
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Cell.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Product.Owned.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Operational.Iris.Memcpy.Defs

/-!
Frozen reader clone at
[`ref_code.v:13–109`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/lib/refcell/ref_code.v#L13-109)
(SHA-256 `3335a0427c5afa4a4baf1046336cf4b24bc63fea012a00d96c144a297903fc99`).
-/

@[expose] public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.RefCell

open Iris Iris.OFE Lifetime Packed
open scoped PosCommMonoidLike

def refCloneIncrement (count tail : Expr) : Expr :=
  .letIn (.named "n") (.read .na1 count)
    (.letIn .anon (.write .na1 count (.binOp .plus (.var "n") (.lit (.int 1)))) tail)

def refCloneReturn (ret x r : Expr) : Expr :=
  .letIn .anon (deleteExpr 1 x) (.app ret [r])

def refCloneCopy (ret x guard r : Expr) : Expr :=
  .letIn .anon (memcpyExpr r (.lit (.int 2)) guard) (refCloneReturn ret x r)

def refCloneAlloc (ret x guard : Expr) : Expr :=
  .letIn (.named "r") (newExpr 2) (refCloneCopy ret x guard (.var "r"))

def refCloneReadCountPtr (ret x guard : Expr) : Expr :=
  .letIn (.named "rc") (.read .na1 (productOffsetPath guard 1))
    (refCloneIncrement (.var "rc") (refCloneAlloc ret x guard))

def refCloneBody (ret x : Expr) : Expr :=
  .letIn (.named "x'") (.read .na1 x) (refCloneReadCountPtr ret x (.var "x'"))

private theorem closed_value_at (v : Value) (scope : List String) :
    v.toExpr.isClosed scope = true :=
  closed_weaken _ v.closed (larger := scope) (by simp)

def refClone : Value := .recursive .anon [.named "return", .named "x"]
  (refCloneBody (.var "return") (.var "x")) (by
    simp [refCloneBody, refCloneReadCountPtr, refCloneIncrement, refCloneAlloc, refCloneCopy,
      refCloneReturn, productOffsetPath, newExpr, memcpyExpr, deleteExpr, closed_value_at,
      Expr.Closed, Expr.isClosed, Expr.areClosed, Expr.letIn, Binder.names, Binder.name?, List.filterMap])

variable {GF : BundledGFunctors} [TypeG GF] [ElemG GF (constOF RefCellGhost)]

noncomputable def refCloneParams (ty : PackedType GF) (wf : TyWf ty) (ab : Lft × Lft) :
    FunctionParams GF 1 :=
  let (α, β) := ab
  let guard := refType β ty
  cellUnaryParams (sharedRef α guard) guard (sharedRefWf α guard (refWf β ty wf)) (refWf β ty wf)

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.RefCell
