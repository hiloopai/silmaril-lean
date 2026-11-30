module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.RefCell.Ref.Clone.Client.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.RefCell.Ref.Clone.Thms

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.RefCell.RefCloneClient

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.RefCell

open Iris Iris.BI Iris.OFE Iris.ProgramLogic Iris.Std Lifetime Packed
open Operational (Location)
open scoped PosCommMonoidLike

variable {GF : BundledGFunctors} [G : TypeG GF] [ElemG GF (constOF RefCellGhost)]
local bi (IProp GF)

/-- The success continuation clones the acquired guard, ends its temporary
shared borrow, and drops the clone and original separately. -/
theorem wp_ref_clone_guard_drop (β : Lft) (ty : PackedType GF) (tid : NaInvPoolName) (orig : Value) :
    ⊢ lftCtx -∗ NonAtomicInvariant.own tid ⊤ -∗ localCtx [(β, [])] -∗
      packedBox (refType β ty) tid [orig] -∗
      WP (Expr.app refCloneGuardCont.toExpr [orig.toExpr])
        {{ v, ⌜v = .lit (.int 1)⌝ ∗ NonAtomicInvariant.own tid ⊤ ∗ localCtx [(β, [])] }} :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.RefCell.wp_ref_clone_guard_drop β ty tid orig

theorem wp_refcell_acquire_clone_drop (β : Lft) (ty : PackedType GF) (tid : NaInvPoolName) (x : Value) :
    ⊢ lftCtx -∗ NonAtomicInvariant.own tid ⊤ -∗ localCtx [(β, [])] -∗
      packedBox (sharedRef β (refcellType ty)) tid [x] -∗
      WP (refcellAcquireCloneDrop x) {{ _v, ⌜True⌝ }} :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.RefCell.wp_refcell_acquire_clone_drop β ty tid x

/-- The actual acquire, case, clone, and drop client for a Boolean RefCell. -/
theorem wp_refcell_bool_acquire_clone_drop (β : Lft) (tid : NaInvPoolName) (x : Value) :
    ⊢ lftCtx -∗ NonAtomicInvariant.own tid ⊤ -∗ localCtx [(β, [])] -∗
      packedBox (sharedRef β (refcellType boolPacked)) tid [x] -∗
      WP (refcellAcquireCloneDrop x) {{ _v, ⌜True⌝ }} :=
  wp_refcell_acquire_clone_drop β boolPacked tid x

/-- At the exact two-reader authority, releasing both represented loans
permits the real exclusive store and yields one writer loan. -/
theorem wp_ref_drop_pair_then_exclusive (tid : NaInvPoolName) (l : Location) (γ : GName)
    (β ν : Lft) (ty : PackedType GF) (first second : Qp) :
    ⊢ lftCtx -∗ ▷ mapsto l 1 (.lit (.int 2)) -∗
      ▷ countAuthority γ (readingState ν (first + second) (oneReader + oneReader)) -∗
      ▷ refcellBranch tid l β ty (readingState ν (first + second) (oneReader + oneReader)) -∗
      lft_tok G.atomicName first ν -∗ readerFragment γ ν first oneReader -∗
      lft_tok G.atomicName second ν -∗ readerFragment γ ν second oneReader -∗
      WP (refDropCountThen (.lit (.loc l)) (refDropCountThen (.lit (.loc l)) (acquireCountStore l))) {{ v,
        ⌜v = .lit .poison⌝ ∗ ∃ writer, refcellInvariant tid l γ β ty ∗ exclusiveLoan tid l γ β writer ty }} :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.RefCell.wp_ref_drop_pair_then_exclusive
    tid l γ β ν ty first second

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.RefCell
