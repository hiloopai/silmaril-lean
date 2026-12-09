module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Continuation.Defs

@[expose] public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing

open Iris

variable {GF : BundledGFunctors} [TypeG GF]
local bi (IProp GF)

/-- Frozen [`cctx_incl`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/cont_context.v#L69-70).
The caller supplies the persistent lifetime registry and external environment.
Each continuation entry carries its own local lifetime context. -/
def ContCtxIncl (E : ExternalCtx) (C D : ContCtx GF) : Prop :=
  ∀ tid : NaInvPoolName, ⊢ lftCtx -∗ externalCtx E -∗ contCtx tid C -∗ contCtx tid D

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing
