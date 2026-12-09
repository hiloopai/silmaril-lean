module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Equalization.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Thms
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Equalization.Thms

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort

open Iris Iris.BI Lifetime

variable {Γ : List VarSort}
variable {GF : BundledGFunctors} [TypeG GF]
local bi (IProp GF)

theorem Edges.interp_equalized (E : Edges Γ) (child parent : LftTerm Γ) (env : Env GF Γ) :
    (E.equalized child parent).interp env =
      equalizedExternal (E.interp env) (env.resolveLft child) (env.resolveLft parent) :=
  rfl

/-- The open instance of frozen
[`lctx_equalize_lft`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/lft_contexts.v#L72-85).
Consume the fractional singleton-parent head. The local tail is returned
at the same fraction and the external assumptions gain both directions. -/
theorem equalize_lifetime_context (E : Edges Γ) (L : LocalLifetimes Γ)
    (child parent : LftTerm Γ) (env : Env GF Γ) (q : Qp) :
    ⊢ lftCtx -∗ externalCtx (E.interp env) -∗ localCtxAt q
        (LocalLifetimes.interp env ((child, [parent]) :: L)) ={⊤}=∗
      externalCtx ((E.equalized child parent).interp env) ∗ localCtxAt q (L.interp env) :=
  lctx_equalize_lft_context (E.interp env) (L.interp env) q (env.resolveLft child) (env.resolveLft parent)

/-- Printed [F-equalize](https://plv.mpi-sws.org/rustbelt/popl18/appendix.pdf#page=11)
and frozen [`type_equivalize_lft`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/programs.v#L101-109).
Both mixed-sort judgments use the same valuation, executable body and
continuation and resource contexts. The full local head is consumed to
establish the two contextual inclusion assumptions. -/
theorem equalize_lifetime (body : BodyJudgment Γ) (child parent : LftTerm Γ)
    (premise : ({ body with external := body.external.equalized child parent }).Valid GF) :
    ({ body with localLifetimes := (child, [parent]) :: body.localLifetimes }).Valid GF :=
  fun env => type_equivalize_lft (body.external.interp env) (body.localLifetimes.interp env)
    (body.continuations.interp env) (body.input.interp env) (env.resolveLft child) (env.resolveLft parent)
    (body.code.interp env) (premise env)

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort
