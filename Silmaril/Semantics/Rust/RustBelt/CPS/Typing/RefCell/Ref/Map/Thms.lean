module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.RefCell.Ref.Map.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Function.Borrowed.Defs

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.RefCell.RefMap

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.RefCell

open Iris Iris.BI Iris.OFE Iris.ProgramLogic Iris.Std Lifetime Packed
open scoped PosCommMonoidLike

variable {GF : BundledGFunctors} [TypeG GF] [ElemG GF (constOF RefCellGhost)]
local bi (IProp GF)

/-- Frozen [`ref_map_type`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/lib/refcell/ref_code.v#L207-262).
The only callback premise is its polymorphic shared-reference function type. -/
theorem ref_map_type (input output env : PackedType GF)
    (iw : TyWf input) (ow : TyWf output) (ew : TyWf env) (f : Value)
    (callback : TypedVal f (functionOwnership (refMapCallbackParams input output env iw ow ew))) :
    TypedVal (refMap f) (functionOwnership (refMapParams input output env iw ow ew)) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.RefCell.ref_map_type input output env iw ow ew f callback

/-- The freshly created callback lifetime is included in the guard's
sharing intersection and the caller function lifetime. These inclusions
suffice for the outlives obligations of both references and of the environment. -/
theorem ref_map_callback_external_sat (input output env : PackedType GF)
    (iw : TyWf input) (ow : TyWf output) (ew : TyWf env) (α ν call κ : Lft) :
    ExternalCtxSat (GF := GF)
      (callExternal ((refMapParams input output env iw ow ew α).external call)
        [lft_intersect α ν, call] κ) []
      ((refMapCallbackParams input output env iw ow ew (lft_intersect α ν)).external κ) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.RefCell.ref_map_callback_external_sat
    input output env iw ow ew α ν call κ

/-- The actual map call returns ownership of the same guard box at the new
pointee type. It restores the original caller lifetime context and pool. -/
theorem wp_ref_map_call (input output env : PackedType GF)
    (iw : TyWf input) (ow : TyWf output) (ew : TyWf env) (α call : Lft)
    (tid : NaInvPoolName) (f k guard e : Value)
    (callback : TypedVal f (functionOwnership (refMapCallbackParams input output env iw ow ew))) :
    let E := (refMapParams input output env iw ow ew α).external call;
    ⊢ lftCtx -∗ externalCtx E -∗ NonAtomicInvariant.own tid ⊤ -∗ localCtx [(call, [])] -∗
      packedBox (refType α input) tid [guard] -∗ packedBox env tid [e] -∗
      (NonAtomicInvariant.own tid ⊤ -∗ localCtx [(call, [])] -∗ packedBox (refType α output) tid [guard] -∗
        WP (Expr.app k.toExpr [guard.toExpr]) {{ _v, True }}) -∗
      WP (Expr.app (refMap f).toExpr [k.toExpr, guard.toExpr, e.toExpr]) {{ _v, True }} :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.RefCell.wp_ref_map_call
    input output env iw ow ew α call tid f k guard e callback

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.RefCell
