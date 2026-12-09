module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.LifetimeInclusion.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Borrow.Defs

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.LifetimeInclusion

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation

open Iris Iris.BI Lifetime

variable {GF : BundledGFunctors} [TypeG GF]

/-- Interpret a syntactic path through the local parent and external
inclusion edges as frozen `lctx_lft_incl`. -/
theorem lifetime_inclusion_interp (E : ExternalCtx) {required : ExternalCtx} {L : LocalCtx}
    {short long : Lft} (available : required ⊆ E) (incl : LifetimeInclusion L required short long) :
    Borrow.LocalLifetimeIncl (GF := GF) E L short long :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.lifetime_inclusion_interp E available incl

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation
