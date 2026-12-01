module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.RefCell.Ref.Thms
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Cell.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Function.LetCall.Defs

/-!
Frozen shared-reader map at
[`ref_code.v:207–262`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/lib/refcell/ref_code.v#L207-262)
(SHA-256 `3335a0427c5afa4a4baf1046336cf4b24bc63fea012a00d96c144a297903fc99`).
-/

@[expose] public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.RefCell

open Iris Iris.OFE Lifetime Packed
open scoped PosCommMonoidLike

def refMapStore (ret guard ptr : Expr) : Expr :=
  .letIn .anon (.write .na1 guard ptr) (.app ret [guard])

def refMapAfter (ret guard result : Expr) : Expr :=
  .letIn (.named "ptr") (.read .na1 result)
    (.letIn .anon (deleteExpr 1 result) (refMapStore ret guard (.var "ptr")))

def refMapInvoke (f ret guard env arg : Expr) : Expr :=
  letCall f [env, arg] (.named "result") (refMapAfter ret guard (.var "result"))

def refMapArg (f ret guard env addr : Expr) : Expr :=
  .letIn (.named "r") (newExpr 1)
    (.letIn .anon (.write .na1 (.var "r") addr) (refMapInvoke f ret guard env (.var "r")))

def refMapRead (f ret guard env : Expr) : Expr :=
  .letIn (.named "x'") (.read .na1 guard) (refMapArg f ret guard env (.var "x'"))

def refMapBody (callOnce ret guard env : Expr) : Expr :=
  .letIn (.named "call_once") callOnce (refMapRead (.var "call_once") ret guard env)

private theorem closed_value_at (v : Value) (scope : List String) :
    v.toExpr.isClosed scope = true :=
  closed_weaken _ v.closed (larger := scope) (by simp)

def refMap (f : Value) : Value :=
  .recursive .anon [.named "return", .named "ref", .named "f"]
    (refMapBody f.toExpr (.var "return") (.var "ref") (.var "f")) (by
      simp [refMapBody, refMapRead, refMapArg, refMapInvoke, refMapAfter, refMapStore,
        letCall, letCallInvoke, endLifetimeExpr, newExpr, deleteExpr, Expr.letCont, Expr.letIn,
        Expr.Closed, Expr.isClosed, Expr.areClosed, Binder.names, Binder.name?, List.filterMap, closed_value_at])

variable {GF : BundledGFunctors} [TypeG GF]

/-- The two argument well-formedness contexts precede their outlives contexts
in frozen `FP_wf`. The return reference carries the callback lifetime. -/
noncomputable def refMapCallbackParams (input output env : PackedType GF)
    (iw : TyWf input) (ow : TyWf output) (ew : TyWf env) (κ : Lft) : FunctionParams GF 2 :=
  let src := sharedRef κ input
  let dst := sharedRef κ output
  let sw := sharedRefWf κ input iw
  let dw := sharedRefWf κ output ow
  ⟨fun call => ew.wfE ++ sw.wfE ++ ty_outlives_E ew call ++ ty_outlives_E sw call ++
    dw.wfE ++ ty_outlives_E dw call, #v[env, src], dst⟩

variable [ElemG GF (constOF RefCellGhost)]

noncomputable def refMapParams (input output env : PackedType GF)
    (iw : TyWf input) (ow : TyWf output) (ew : TyWf env) (α : Lft) : FunctionParams GF 2 :=
  let src := refType α input
  let dst := refType α output
  let sw := refWf α input iw
  let dw := refWf α output ow
  ⟨fun call => sw.wfE ++ ew.wfE ++ ty_outlives_E sw call ++ ty_outlives_E ew call ++
    dw.wfE ++ ty_outlives_E dw call, #v[src, env], dst⟩

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.RefCell
