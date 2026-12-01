module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.RefCell.RefMut.Map.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Function.Borrowed.Defs

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.RefCell.RefMutMap

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.RefCell

open Iris Iris.BI Iris.OFE Iris.ProgramLogic Iris.Std Lifetime Packed
open scoped PosCommMonoidLike

variable {GF : BundledGFunctors} [TypeG GF] [ElemG GF (constOF RefCellGhost)]
local bi (IProp GF)

/-- Frozen [`refmut_map_type`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/lib/refcell/refmut_code.v#L153-209).
The callback consumes the input unique reference and returns a unique
reference at the same lifetime. -/
theorem refmut_map_type (input output env : PackedType GF)
    (iw : TyWf input) (ow : TyWf output) (ew : TyWf env) (f : Value)
    (callback : TypedVal f (functionOwnership (refmutMapCallbackParams input output env iw ow ew))) :
    TypedVal (refmutMap f) (functionOwnership (refmutMapParams input output env iw ow ew)) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.RefCell.refmut_map_type input output env iw ow ew f callback

theorem refmut_map_callback_external_sat (input output env : PackedType GF)
    (iw : TyWf input) (ow : TyWf output) (ew : TyWf env) (α ν call κ : Lft) :
    ExternalCtxSat (GF := GF)
      (callExternal ((refmutMapParams input output env iw ow ew α).external call)
        [lft_intersect α ν, call] κ) []
      ((refmutMapCallbackParams input output env iw ow ew (lft_intersect α ν)).external κ) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.RefCell.refmut_map_callback_external_sat
    input output env iw ow ew α ν call κ

/-- Execute the boxed call and return the same guard allocation at the new
pointee type with the caller context and pool restored. -/
theorem wp_refmut_map_call (input output env : PackedType GF)
    (iw : TyWf input) (ow : TyWf output) (ew : TyWf env) (α call : Lft)
    (tid : NaInvPoolName) (f k guard e : Value)
    (callback : TypedVal f (functionOwnership (refmutMapCallbackParams input output env iw ow ew))) :
    let E := (refmutMapParams input output env iw ow ew α).external call;
    ⊢ lftCtx -∗ externalCtx E -∗ NonAtomicInvariant.own tid ⊤ -∗ localCtx [(call, [])] -∗
      packedBox (refmutType α input) tid [guard] -∗ packedBox env tid [e] -∗
      (NonAtomicInvariant.own tid ⊤ -∗ localCtx [(call, [])] -∗ packedBox (refmutType α output) tid [guard] -∗
        WP (Expr.app k.toExpr [guard.toExpr]) {{ _v, True }}) -∗
      WP (Expr.app (refmutMap f).toExpr [k.toExpr, guard.toExpr, e.toExpr]) {{ _v, True }} :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.RefCell.wp_refmut_map_call
    input output env iw ow ew α call tid f k guard e callback

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.RefCell
