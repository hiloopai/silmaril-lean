module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.RefCell.GetMut.Client.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.RefCell.GetMut.Thms
public import Iris.Instances.Lib.GhostVar

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.RefCell.GetMutClient

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.RefCell

open Iris Iris.BI Iris.OFE Iris.Std Iris.ProgramLogic
open scoped PosCommMonoidLike

variable {GF : BundledGFunctors} [TypeG GF] [ElemG GF (constOF RefCellGhost)] [GhostVarG GF Bool]
local bi (IProp GF)

/-- Build an owned RefCell holding false, write true through the boxed
payload loan, and end that loan before extracting and reading the value.
The proof uses a ghost variable to certify that the read returns exactly true. -/
theorem wp_refcell_get_mut_client (E : ExternalCtx) (L : LocalCtx) (tid : NaInvPoolName) :
    ⊢ lftCtx -∗ externalCtx E -∗ NonAtomicInvariant.own tid ⊤ -∗ localCtx L -∗
      WP refcellGetMutClient {{ v, ⌜v = .lit (.int 1)⌝ ∗ NonAtomicInvariant.own tid ⊤ ∗ localCtx L }} :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.RefCell.wp_refcell_get_mut_client E L tid

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.RefCell
