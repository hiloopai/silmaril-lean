module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.RefCell.GetMut.Defs

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.RefCell.GetMut

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.RefCell

open Iris Iris.BI Iris.OFE Iris.Std Iris.ProgramLogic Lifetime Packed Shared.UniqueRef
open Operational (Location)
open scoped PosCommMonoidLike

variable {GF : BundledGFunctors} [G : TypeG GF]
local bi (IProp GF)

/-- Split the original owned layout at the count cell. The bound on the
count remains inside the count borrow, and the payload starts at offset one. -/
theorem bor_refcell_split (ty : PackedType GF) (α : Lft) (tid : NaInvPoolName) (base : Location)
    (E : CoPset) (hE : ↑lftN ⊆ E) :
    ⊢ lftCtx -∗ bor G.atomicName G.intersectionName α (ownedCells base (refcellOwnership ty) tid) ={E}=∗
      bor G.atomicName G.intersectionName α (refcellCountAt base) ∗
      bor G.atomicName G.intersectionName α (ownedCells (base.shift 1) ty.own tid) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.RefCell.bor_refcell_split ty α tid base E hE

/-- Reborrow under an included lifetime. Its death returns the original
whole-cell unique reference, with the count and current payload at their original addresses. -/
theorem refcell_payload_reborrow (ty : PackedType GF) (α β : Lft) (tid : NaInvPoolName)
    (base : Location) (E : CoPset) (hE : ↑lftN ⊆ E) :
    ⊢ lftCtx -∗ lft_incl G.atomicName α β -∗
      uniqOwnership β (refcellOwnership ty) tid [.lit (.loc base)] ={E}=∗
      uniqOwnership α ty.own tid [.lit (.loc (base.shift 1))] ∗
      (lft_dead G.atomicName α ={E}=∗ uniqOwnership β (refcellOwnership ty) tid [.lit (.loc base)]) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.RefCell.refcell_payload_reborrow ty α β tid base E hE

variable [ElemG GF (constOF RefCellGhost)]

/-- Frozen [`refcell_get_mut_type`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/lib/refcell/refcell_code.v#L83-117). -/
theorem refcell_get_mut_type (ty : PackedType GF) (wf : TyWf ty) :
    TypedVal refcellGetMut (refcellGetMutType ty wf).own :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.RefCell.refcell_get_mut_type ty wf

/-- Load the whole-cell pointer, store its payload offset into the same
argument box, and jump with that box at the new unique reference type. -/
theorem wp_refcell_get_mut_call (α : Lft) (ty : PackedType GF) (tid : NaInvPoolName)
    (k x : Value) (post : Value → IProp GF) :
    ⊢ lftCtx -∗ packedBox (packedUniqueRef α (refcellType ty)) tid [x] -∗
      (packedBox (packedUniqueRef α ty) tid [x] -∗ WP (Expr.app k.toExpr [x.toExpr]) {{ post }}) -∗
      WP (Expr.app refcellGetMut.toExpr [k.toExpr, x.toExpr]) {{ post }} :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.RefCell.wp_refcell_get_mut_call α ty tid k x post

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.RefCell
