module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.RefCell.Ref.Clone.Defs

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.RefCell.RefClone

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.RefCell

open Iris Iris.BI Iris.OFE Iris.ProgramLogic Iris.Std Lifetime Packed
open Operational (Location)
open scoped PosCommMonoidLike

variable {GF : BundledGFunctors} [G : TypeG GF] [ElemG GF (constOF RefCellGhost)]
local bi (IProp GF)

/-- Frozen [`ref_clone_type`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/lib/refcell/ref_code.v#L46-109). -/
theorem ref_clone_type (ty : PackedType GF) (wf : TyWf ty) :
    TypedVal refClone (functionOwnership (refCloneParams ty wf)) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.RefCell.ref_clone_type ty wf

/-- The real count read and increment issue a separate reader loan while
preserving the original fragment and rebuilding the count invariant. -/
theorem wp_ref_clone_increment (tid : NaInvPoolName) (l : Location) (γ : GName)
    (δ ν : Lft) (original : PackedType GF) (p : Qp)
    (tail : Expr) (closed : tail.Closed []) (post : Value → IProp GF) :
    ⊢ ▷ refcellInvariant tid l γ δ original -∗ ▷ readerFragment γ ν p oneReader -∗
      (refcellInvariant tid l γ δ original -∗ readerFragment γ ν p oneReader -∗
        (∃ q : Qp, lft_tok G.atomicName q ν ∗ readerFragment γ ν q oneReader) -∗
        WP tail {{ post }}) -∗ WP (refCloneIncrement (.lit (.loc l)) tail) {{ post }} :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.RefCell.wp_ref_clone_increment
    tid l γ δ ν original p tail closed post

/-- The clone call restores the pool and both local lifetime loans before
passing the new two-cell reader guard to the continuation. -/
theorem wp_ref_clone_call (E : ExternalCtx) (L : LocalCtx) (α β : Lft) (ty : PackedType GF)
    (aliveA : LocalLifetimeAlive (GF := GF) E L α) (aliveB : LocalLifetimeAlive (GF := GF) E L β)
    (tid : NaInvPoolName) (k x : Value) (post : Value → IProp GF) :
    ⊢ lftCtx -∗ externalCtx E -∗ NonAtomicInvariant.own tid ⊤ -∗ localCtx L -∗
      packedBox (sharedRef α (refType β ty)) tid [x] -∗
      (∀ r : Value, NonAtomicInvariant.own tid ⊤ -∗ localCtx L -∗ packedBox (refType β ty) tid [r] -∗
        WP (Expr.app k.toExpr [r.toExpr]) {{ post }}) -∗
      WP (Expr.app refClone.toExpr [k.toExpr, x.toExpr]) {{ post }} :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.RefCell.wp_ref_clone_call
    E L α β ty aliveA aliveB tid k x post

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.RefCell
