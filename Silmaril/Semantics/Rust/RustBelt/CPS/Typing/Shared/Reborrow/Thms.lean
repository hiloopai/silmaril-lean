module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Borrow.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Context.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.PackedType.Defs

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.Shared.Reborrow

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Shared

open Iris Lifetime Packed

variable {GF : BundledGFunctors} [TypeG GF]

/-- Frozen [shared reborrow](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/shr_bor.v#L74-83).
Shorten the hasty shared view and keep its original interpretation behind
the original lifetime's death wand at the same path. -/
theorem tctx_reborrow_shr (E : ExternalCtx) (L : LocalCtx) (p : Expr) (ty : PackedType GF)
    {long short : Lft} (incl : Borrow.LocalLifetimeIncl (GF := GF) E L short long) :
    TypeCtxIncl E L [.hasty p (sharedRef long ty).own]
      [.hasty p (sharedRef short ty).own, .blocked p long (sharedRef long ty).own] :=
  Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.Shared.tctx_reborrow_shr E L p ty incl

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Shared
