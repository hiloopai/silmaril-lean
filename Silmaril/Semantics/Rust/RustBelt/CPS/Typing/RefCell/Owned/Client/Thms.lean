module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.RefCell.Owned.Client.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.RefCell.Owned.Thms

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.RefCell.OwnedClient

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.RefCell

open Iris Iris.BI Iris.OFE Iris.ProgramLogic Iris.Std Packed
open scoped PosCommMonoidLike

variable {GF : BundledGFunctors} [TypeG GF] [ElemG GF (constOF RefCellGhost)]
local bi (IProp GF)

/-- Runs the paired library closures at width zero from a freshly allocated
unit box, then deletes the result and returns the original caller resources. -/
theorem wp_refcell_unit_client (E : ExternalCtx) (L : LocalCtx) (tid : NaInvPoolName) :
    ⊢ lftCtx -∗ externalCtx E -∗ NonAtomicInvariant.own tid ⊤ -∗ localCtx L -∗
      WP refcellUnitClient {{ v, ⌜v = .lit (.int 0)⌝ ∗ NonAtomicInvariant.own tid ⊤ ∗ localCtx L }} :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.RefCell.wp_refcell_unit_client E L tid

/-- Allocates and initializes a Boolean box, calls both closures, reads and
deletes the recovered box, and returns Boolean ownership and caller resources. -/
theorem wp_refcell_bool_client (E : ExternalCtx) (L : LocalCtx) (tid : NaInvPoolName) :
    ⊢ lftCtx -∗ externalCtx E -∗ NonAtomicInvariant.own tid ⊤ -∗ localCtx L -∗
      WP refcellBoolClient {{ v, boolOwnership tid [v] ∗ NonAtomicInvariant.own tid ⊤ ∗ localCtx L }} :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.RefCell.wp_refcell_bool_client E L tid

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.RefCell
