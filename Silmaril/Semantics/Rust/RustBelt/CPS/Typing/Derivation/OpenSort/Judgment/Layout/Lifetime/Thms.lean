module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Layout.Lifetime.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Layout.Thms

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSortLayoutLifetime

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort

open Iris

variable {Γ : List VarSort}
variable {GF : BundledGFunctors} [TypeG GF]

/-- Frozen [F-newlft](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/programs.v#L149-160).
The new scope is instantiated with the lifetime built from the actual
fresh atom and the caller's parents. -/
theorem layout_new_lifetime (body : LayoutBodyJudgment Γ) (parents : List (LftTerm Γ))
    (tail : (body.newLifetimeTail parents).Valid GF) :
    ({body with code := .newLifetime body.code}).Valid GF :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.layout_new_lifetime body parents tail

/-- Frozen [ordered unblocking](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/type_context.v#L291-310)
uses the actual death token at the interpreted lifetime. -/
theorem UnblockLayout.interp {κ : LftTerm Γ} {T U : LayoutResources Γ}
    (step : UnblockLayout κ T U) (env : Env GF Γ) :
    UnblockTctx (env.resolveLft κ) (T.interp env) (U.interp env) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.unblock_layout step env

/-- Frozen [F-endlft](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/programs.v#L164-175).
Consume the head local lifetime entry and discharge the matching blocks
using the resulting death token. -/
theorem layout_end_lifetime (body : LayoutBodyJudgment Γ) (κ : LftTerm Γ)
    (parents : List (LftTerm Γ)) {input : LayoutResources Γ}
    (step : UnblockLayout κ input body.input) (tail : body.Valid GF) :
    (body.endLifetime κ parents input).Valid GF :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.layout_end_lifetime body κ parents step tail

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort
