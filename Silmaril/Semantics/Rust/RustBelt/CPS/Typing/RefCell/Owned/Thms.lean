module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.RefCell.Owned.Defs

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.RefCell.Owned

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.RefCell

open Iris Iris.BI Iris.OFE Iris.ProgramLogic Iris.Std Packed
open scoped PosCommMonoidLike

variable {GF : BundledGFunctors} [TypeG GF] [ElemG GF (constOF RefCellGhost)]
local bi (IProp GF)

/-- Frozen [`refcell_new_type`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/lib/refcell/refcell_code.v#L15-45).
The function constructs a boxed RefCell from the owned boxed payload. -/
theorem refcell_new_type (ty : PackedType GF) (wf : TyWf ty) :
    TypedVal (refcellNew ty.size) (packedUnaryFunction (refcellNewParams ty wf)).own :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.RefCell.refcell_new_type ty wf

/-- Frozen [`refcell_into_inner_type`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/lib/refcell/refcell_code.v#L48-81).
The function returns a boxed payload and consumes the whole owned RefCell. -/
theorem refcell_into_inner_type (ty : PackedType GF) (wf : TyWf ty) :
    TypedVal (refcellIntoInner ty.size) (packedUnaryFunction (refcellIntoInnerParams ty wf)).own :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.RefCell.refcell_into_inner_type ty wf

/-- Run the actual allocating constructor, zero store, payload copy and input
deletion. Give the boxed RefCell and the caller context and pool to the continuation. -/
theorem wp_refcell_new_call (E : ExternalCtx) (L : LocalCtx) (tid : NaInvPoolName)
    (ty : PackedType GF) (k x : Value) (post : Value → IProp GF) :
    ⊢ lftCtx -∗ externalCtx E -∗ NonAtomicInvariant.own tid ⊤ -∗ localCtx L -∗
      packedBox ty tid [x] -∗
      (∀ r : Value, NonAtomicInvariant.own tid ⊤ -∗ localCtx L -∗ packedBox (refcellType ty) tid [r] -∗
        WP (Expr.app k.toExpr [r.toExpr]) {{ post }}) -∗
      WP (Expr.app (refcellNew ty.size).toExpr [k.toExpr, x.toExpr]) {{ post }} :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.RefCell.wp_refcell_new_call E L tid ty k x post

/-- Run the actual payload copy out of the owned count-plus-payload block,
then free that block before invoking the continuation. -/
theorem wp_refcell_into_inner_call (E : ExternalCtx) (L : LocalCtx) (tid : NaInvPoolName)
    (ty : PackedType GF) (k x : Value) (post : Value → IProp GF) :
    ⊢ lftCtx -∗ externalCtx E -∗ NonAtomicInvariant.own tid ⊤ -∗ localCtx L -∗
      packedBox (refcellType ty) tid [x] -∗
      (∀ r : Value, NonAtomicInvariant.own tid ⊤ -∗ localCtx L -∗ packedBox ty tid [r] -∗
        WP (Expr.app k.toExpr [r.toExpr]) {{ post }}) -∗
      WP (Expr.app (refcellIntoInner ty.size).toExpr [k.toExpr, x.toExpr]) {{ post }} :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.RefCell.wp_refcell_into_inner_call E L tid ty k x post

theorem wp_refcell_roundtrip (E : ExternalCtx) (L : LocalCtx) (tid : NaInvPoolName)
    (ty : PackedType GF) (k x : Value) (post : Value → IProp GF) :
    ⊢ lftCtx -∗ externalCtx E -∗ NonAtomicInvariant.own tid ⊤ -∗ localCtx L -∗ packedBox ty tid [x] -∗
      (∀ r : Value, NonAtomicInvariant.own tid ⊤ -∗ localCtx L -∗ packedBox ty tid [r] -∗
        WP (Expr.app k.toExpr [r.toExpr]) {{ post }}) -∗
      WP (refcellRoundtrip ty.size k x) {{ post }} :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.RefCell.wp_refcell_roundtrip E L tid ty k x post

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.RefCell
