module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.BeginLifetime.Defs

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.BeginLifetime

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing

open Iris Iris.BI Lifetime

variable {GF : BundledGFunctors} [TypeG GF]
local bi (IProp GF)

/-- The same frozen allocation rule with the generated singleton visible
in the body premise. -/
theorem type_newlft_with_atom (E : ExternalCtx) (L : LocalCtx) (C : ContCtx GF) (T : TypeCtx GF)
    (parents : List Lft) (e : Expr) (closed : e.Closed []) :
    (∀ a : AtomicLft, typedBody E ((lifetimeWithParents parents a, parents) :: L) C T e) ⊢
      typedBody E L C T (.letIn .anon newLifetimeExpr e) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.type_newlft_with_atom E L C T parents e closed

/-- Frozen [`type_newlft`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/programs.v#L149-160).
Allocate a fresh singleton and enter the body with a local entry at its
intersection with the parent list. The entry holds the full fresh token
and its boxed ending wand. -/
theorem type_newlft (E : ExternalCtx) (L : LocalCtx) (C : ContCtx GF) (T : TypeCtx GF)
    (parents : List Lft) (e : Expr) (closed : e.Closed []) :
    (∀ κ : Lft, typedBody E ((κ, parents) :: L) C T e) ⊢
      typedBody E L C T (.letIn .anon newLifetimeExpr e) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.type_newlft E L C T parents e closed

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing
