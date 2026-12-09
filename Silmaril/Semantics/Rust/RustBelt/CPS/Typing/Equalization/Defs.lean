module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Borrow.Defs

@[expose] public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing

open Iris Lifetime
open Borrow (LocalLifetimeIncl)

variable {GF : BundledGFunctors} [TypeG GF]

/-- Frozen [`lctx_lft_eq`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/lft_contexts.v#L89-93)
is mutual inclusion in the same external and local lifetime environments. -/
def LocalLifetimeEq (E : ExternalCtx) (L : LocalCtx) (κ κ' : Lft) : Prop :=
  LocalLifetimeIncl (GF := GF) E L κ κ' ∧ LocalLifetimeIncl (GF := GF) E L κ' κ

/-- Add the two directed external inclusions supplied by equalization. -/
def equalizedExternal (E : ExternalCtx) (κ parent : Lft) : ExternalCtx :=
  (κ, parent) :: (parent, κ) :: E

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing
