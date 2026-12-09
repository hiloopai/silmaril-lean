module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Lifetime.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Thms

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSortLifetime

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort

open Iris Lifetime

variable {Γ : List VarSort}
variable {GF : BundledGFunctors} [TypeG GF]

theorem Substitution.environment_weakenLft (env : Env GF Γ) (κ : Lft) :
    Substitution.environment Substitution.weakenLft (env.extend (s := .lft) κ) = env :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.environment_weaken_lft env κ

/-- Forget the new sort slot everywhere except the head local-lifetime entry. -/
theorem BodyJudgment.newLifetimeTail_at (body : BodyJudgment Γ) (parents : List (LftTerm Γ))
    (env : Env GF Γ) (κ : Lft) :
    (body.newLifetimeTail parents).at (env.extend (s := .lft) κ) =
      typedBody (body.external.interp env) ((κ, parents.map env.resolveLft) :: body.localLifetimes.interp env)
        (body.continuations.interp env) (body.input.interp env) (body.code.interp env) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.new_lifetime_tail_at body parents env κ

/-- Printed [F-newlft](https://plv.mpi-sws.org/rustbelt/popl18/appendix.pdf#page=12)
and frozen [type_newlft](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/programs.v#L149-160).
The tail's nearest lifetime variable denotes the intersection of the
parents and the atom allocated by the rule. -/
theorem new_lifetime (body : BodyJudgment Γ) (parents : List (LftTerm Γ))
    (tail : (body.newLifetimeTail parents).Valid GF) :
    ({ body with code := .newLifetime body.code }).Valid GF :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.new_lifetime body parents tail

/-- Interpret the three ordered cases of frozen
[UnblockTctx](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/type_context.v#L291-310). -/
theorem UnblockResources.interp {κ : LftTerm Γ} {T U : Resources Γ}
    (step : UnblockResources κ T U) (env : Env GF Γ) :
    UnblockTctx (env.resolveLft κ) (T.interp env) (U.interp env) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.unblock_resources step env

/-- Frozen [type_endlft](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/programs.v#L164-175)
with its interpretation-level unblock premise, which can also handle
distinct lifetime atoms whose interpretations agree. -/
theorem end_lifetime_of_unblock (body : BodyJudgment Γ) (κ : LftTerm Γ)
    (parents : List (LftTerm Γ)) (input : Resources Γ)
    (unblock : ∀ env : Env GF Γ, UnblockTctx (env.resolveLft κ) (input.interp env) (body.input.interp env))
    (tail : body.Valid GF) : (body.endLifetime κ parents input).Valid GF :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.end_lifetime_of_unblock body κ parents input unblock tail

/-- Open F-endlft with ordered, syntax-level unblock evidence. -/
theorem end_lifetime (body : BodyJudgment Γ) (κ : LftTerm Γ)
    (parents : List (LftTerm Γ)) {input : Resources Γ}
    (unblock : UnblockResources κ input body.input) (tail : body.Valid GF) :
    (body.endLifetime κ parents input).Valid GF :=
  end_lifetime_of_unblock body κ parents input (unblock.interp ·) tail

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort
