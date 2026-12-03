module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Call.Defs

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSortCall

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort

open Iris Lifetime Packed

variable {Γ Δ : List VarSort} {m n : Nat}
variable {GF : BundledGFunctors} [TypeG GF]

theorem Substitution.environment_selectLfts (choices : Vector (LftTerm Γ) m) (env : Env GF Γ) :
    Substitution.environment (Substitution.selectLfts choices) env =
      env.extendLfts (choices.map env.resolveLft) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.select_lfts_environment choices env

/-- Interpret substituted signatures with the same selected vector and
fresh call binder. The equality includes the generated `FP_wf` edges. -/
theorem CallSignature.interp_subst (sig : CallSignature Γ m n) (σ : Substitution Γ Δ)
    (env : Env GF Δ) (selected : Vector Lft m) :
    (sig.subst σ).interp env selected = sig.interp (σ.environment env) selected :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.call_signature_subst sig σ env selected

theorem Types.interp_toList (tys : Types Γ n) (env : Env GF Γ) :
    (tys.interp env).toList = tys.toList.map (·.interp env) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.interp_toList tys env

theorem CallSignature.inputs_interp (sig : CallSignature Γ m n) (choices : Vector (LftTerm Γ) m)
    (paths : Vector (Path Γ) n) (env : Env GF Γ) :
    (sig.inputs choices paths).interp env =
      callPathInputs (sig.interp env (choices.map env.resolveLft)) (paths.toList.map (Path.interp env)) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.call_signature_inputs sig choices paths env

theorem CallSignature.specializeResult_interp (sig : CallSignature Γ m n)
    (choices : Vector (LftTerm Γ) m) (env : Env GF Γ) :
    ((sig.specializeResult choices).interp env).ty =
      (sig.interp env (choices.map env.resolveLft)).result :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.call_signature_result sig choices env

/-- Open F-call ([appendix p. 12](https://plv.mpi-sws.org/rustbelt/popl18/appendix.pdf#page=12),
[frozen `type_call'` and `type_call`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/function.v#L324-362)).
For each ambient valuation, check the original lifetime, extraction and
return premises. The target is a unary continuation already at the
caller's entry lifetimes, with its demand scoped over the actual result. -/
theorem call {E : Edges Γ} {L : LocalLifetimes Γ} {C : Continuations Γ}
    {T rest : Resources Γ} (sig : CallSignature Γ m n) (site : CallSite Γ m n)
    (lent : List (LftTerm Γ)) (demand : Resources (.val :: Γ))
    (callable : .hasty site.callee sig.type ∈ T)
    (alive : ∀ env : Env GF Γ, ∀ κ ∈ lent.map env.resolveLft,
      LocalLifetimeAlive (GF := GF) (E.interp env) (L.interp env) κ)
    (satisfies : ∀ (env : Env GF Γ) (fresh : Lft),
      ExternalCtxSat (GF := GF) (callExternal (E.interp env) (lent.map env.resolveLft) fresh)
        (L.interp env) ((sig.interp env (site.selected.map env.resolveLft)).external fresh))
    (extract : ∀ env : Env GF Γ, TypeCtxExtractCtx (E.interp env) (L.interp env)
      ((sig.inputs site.selected site.args).interp env) (T.interp env) (rest.interp env))
    (target : ⟨site.target, L, 1, demand⟩ ∈ C)
    (transfer : ∀ (env : Env GF Γ) (r : Value),
      TypeCtxIncl (E.interp env) (L.interp env)
        (.hasty r.toExpr (packedBox ((sig.specializeResult site.selected).interp env).ty) :: rest.interp env)
        (demand.interp (env.extend (s := .val) r))) :
    (BodyJudgment.mk E L C T site.code).Valid GF :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.call_valid
    sig site lent demand callable alive satisfies extract target transfer

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort
