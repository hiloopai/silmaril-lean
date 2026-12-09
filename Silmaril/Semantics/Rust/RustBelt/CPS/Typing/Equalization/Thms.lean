module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Equalization.Defs

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.Equalization

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing

open Iris Iris.BI Lifetime
open Borrow (LocalLifetimeIncl)

variable {GF : BundledGFunctors} [TypeG GF]
local bi (IProp GF)

/-- Reflexivity of contextual lifetime inclusion. -/
theorem lctx_lft_incl_refl (E : ExternalCtx) (L : LocalCtx) (κ : Lft) :
    LocalLifetimeIncl (GF := GF) E L κ κ :=
  Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.lctx_lft_incl_refl E L κ

/-- Composition of contextual lifetime inclusions at the same caller fraction. -/
theorem lctx_lft_incl_trans (E : ExternalCtx) (L : LocalCtx) {κ κ' κ'' : Lft}
    (first : LocalLifetimeIncl (GF := GF) E L κ κ') (second : LocalLifetimeIncl (GF := GF) E L κ' κ'') :
    LocalLifetimeIncl (GF := GF) E L κ κ'' :=
  Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.lctx_lft_incl_trans E L first second

/-- Frozen [`lctx_lft_incl_external`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/lft_contexts.v#L141-146). -/
theorem lctx_lft_incl_external (E : ExternalCtx) (L : LocalCtx) {κ κ' : Lft}
    (member : (κ, κ') ∈ E) : LocalLifetimeIncl (GF := GF) E L κ κ' :=
  Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.lctx_lft_incl_external E L member

/-- Frozen [`lctx_lft_eq_equivalence`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/lft_contexts.v#L115-120). -/
theorem lctx_lft_eq_equivalence (E : ExternalCtx) (L : LocalCtx) :
    Equivalence (LocalLifetimeEq (GF := GF) E L) :=
  Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.lctx_lft_eq_equivalence E L

/-- Frozen [`lctx_lft_incl_proper`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/lft_contexts.v#L111-113). -/
theorem lctx_lft_incl_congr (E : ExternalCtx) (L : LocalCtx) {κ α κ' α' : Lft}
    (left : LocalLifetimeEq (GF := GF) E L κ α) (right : LocalLifetimeEq (GF := GF) E L κ' α') :
    LocalLifetimeIncl (GF := GF) E L κ κ' ↔ LocalLifetimeIncl (GF := GF) E L α α' :=
  Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.lctx_lft_incl_congr E L left right

/-- The external inclusions introduced by equalization witness contextual lifetime equality. -/
theorem equalized_external_lft_eq (E : ExternalCtx) (L : LocalCtx) (κ parent : Lft) :
    LocalLifetimeEq (GF := GF) (equalizedExternal E κ parent) L κ parent :=
  Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.equalized_external_lft_eq E L κ parent

/-- Frozen [`lctx_equalize_lft`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/lft_contexts.v#L72-85).
Consume the singleton-parent local entry and install its fresh token in
an invariant, giving both persistent external inclusions. -/
theorem lctx_equalize_lft (q : Qp) (κ parent : Lft) :
    ⊢ lftCtx -∗ localLifetimeAt (GF := GF) q κ [parent] ={⊤}=∗
      lifetimeIncl κ parent ∗ lifetimeIncl parent κ :=
  Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.lctx_equalize_lft q κ parent

/-- Equalize the head entry, retaining the exact tail context at its original fraction. -/
theorem lctx_equalize_lft_context (E : ExternalCtx) (L : LocalCtx) (q : Qp) (κ parent : Lft) :
    ⊢ lftCtx -∗ externalCtx E -∗ localCtxAt (GF := GF) q ((κ, [parent]) :: L) ={⊤}=∗
      externalCtx (equalizedExternal E κ parent) ∗ localCtxAt q L :=
  Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.lctx_equalize_lft_context E L q κ parent

/-- Entailment form of frozen [F-equalize](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/programs.v#L101-109).
The pool, continuation context and type context pass through unchanged. -/
theorem typed_body_equalize_lft (E : ExternalCtx) (L : LocalCtx) (C : ContCtx GF)
    (T : TypeCtx GF) (κ parent : Lft) (e : Expr) :
    typedBody (equalizedExternal E κ parent) L C T e ⊢
      typedBody E ((κ, [parent]) :: L) C T e :=
  Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.typed_body_equalize_lft E L C T κ parent e

/-- Frozen [`type_equivalize_lft`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/programs.v#L101-109). -/
theorem type_equivalize_lft (E : ExternalCtx) (L : LocalCtx) (C : ContCtx GF)
    (T : TypeCtx GF) (κ parent : Lft) (e : Expr)
    (body : ⊢ typedBody (equalizedExternal E κ parent) L C T e) :
    ⊢ typedBody E ((κ, [parent]) :: L) C T e :=
  .trans body (typed_body_equalize_lft E L C T κ parent e)

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing
