module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.LifetimeInclusion.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Borrow.Defs
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Unique.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Equalization.Thms

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation

open Silmaril.Semantics.Rust.RustBelt
open Silmaril.Semantics.Rust.RustBelt.CPS.Typing
open Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation
open Iris Iris.BI Lifetime

variable {GF : BundledGFunctors} [TypeG GF]

theorem lifetime_inclusion_interp (E : ExternalCtx) {required : ExternalCtx} {L : LocalCtx}
    {short long : Lft} (available : required ⊆ E) (incl : LifetimeInclusion L required short long) :
    Borrow.LocalLifetimeIncl (GF := GF) E L short long := by
  induction incl with
  | refl κ => exact lctx_lft_incl_refl E L κ
  | localParent entry member => exact lctx_lft_incl_local E L _ _ _ entry member
  | externalEdge edge => exact lctx_lft_incl_external E L (available edge)
  | trans _ _ first second => exact lctx_lft_incl_trans E L first second

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation
