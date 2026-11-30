module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.RefCell.Deref.Client.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.RefCell.Deref.Thms

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.RefCell.DerefClient

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.RefCell

open Iris Iris.BI Iris.OFE Iris.ProgramLogic Iris.Std Lifetime Packed
open scoped PosCommMonoidLike

variable {GF : BundledGFunctors} [TypeG GF] [ElemG GF (constOF RefCellGhost)]
local bi (IProp GF)

/-- The success continuation restores the full parent local context and the
same non-atomic pool after ending the reborrow and dropping the guard. -/
theorem wp_refmut_deref_end_drop (β : Lft) (ty : PackedType GF) (tid : NaInvPoolName) (g : Value) :
    ⊢ lftCtx -∗ NonAtomicInvariant.own tid ⊤ -∗ localCtx [(β, [])] -∗
      packedBox (refmutType β ty) tid [g] -∗
      WP (Expr.app guardDerefHandler.toExpr [g.toExpr]) {{ guardDerefPost β tid }} :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.RefCell.wp_refmut_deref_end_drop β ty tid g

/-- Run the actual exclusive acquisition and case on the boxed Option. The
Some branch passes the actual guard to the dereference/end/drop continuation.
The None branch frees its Option, including the padding. -/
theorem wp_refcell_acquire_deref_end_drop (β : Lft) (ty : PackedType GF)
    (tid : NaInvPoolName) (x : Value) :
    ⊢ lftCtx -∗ NonAtomicInvariant.own tid ⊤ -∗ localCtx [(β, [])] -∗
      packedBox (sharedRef β (refcellType ty)) tid [x] -∗
      WP (refcellAcquireDerefEndDrop x) {{ _v, ⌜True⌝ }} :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.RefCell.wp_refcell_acquire_deref_end_drop β ty tid x

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.RefCell
