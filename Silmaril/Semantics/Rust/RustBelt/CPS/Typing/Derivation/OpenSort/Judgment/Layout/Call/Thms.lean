module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Layout.Call.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Call.External.Thms
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Layout.Inclusion.Thms

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSortLayoutCall

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort

open Iris Iris.BI Lifetime Packed

variable {Γ Δ : List VarSort} {m n : Nat}
variable {GF : BundledGFunctors} [TypeG GF]
local bi (IProp GF)

theorem LayoutCallSite.code_interp_subst (site : LayoutCallSite Γ m n) (σ : Substitution Γ Δ)
    (env : Env GF Δ) :
    (site.subst σ).code.interp env = site.code.interp (σ.environment env) :=
  site.code.interp_subst σ env

theorem LayoutCallSite.inputs_interp (site : LayoutCallSite Γ m n) (sig : CallSignature Γ m n)
    (env : Env GF Γ) :
    (site.inputs sig).interp env =
      callPathInputs (sig.interp env (site.selected.map env.resolveLft))
        (site.args.toList.map (LayoutPath.interp env)) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.layout_call_inputs site sig env

theorem LayoutCallSite.result_interp (site : LayoutCallSite Γ m n) (sig : CallSignature Γ m n)
    (env : Env GF Γ) (r : Value) :
    (site.result sig).interp (env.extend (s := .val) r) =
      .hasty r.toExpr (packedBox (sig.interp env (site.selected.map env.resolveLft)).result) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.layout_call_result site sig env r

/-- Frozen [open F-call](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/function.v#L324-362)
with checked layout extraction and return inclusion. The external
obligations are those of the specialized signature at the fresh call lifetime. -/
theorem layout_call_of_external_sat {E : Edges Γ} {L : LocalLifetimes Γ} {C : LayoutContinuations Γ}
    {T rest : LayoutResources Γ} (sig : CallSignature Γ m n) (site : LayoutCallSite Γ m n)
    (lent : List (LftTerm Γ)) (demand : LayoutResources (.val :: Γ))
    (callable : site.callee.hasty sig.type ∈ T)
    (alive : ∀ κ ∈ lent, LifetimeAlive E L κ)
    (satisfies : ∀ (env : Env GF Γ) (fresh : Lft),
      ExternalCtxSat (GF := GF) (callExternal (E.interp env) (lent.map env.resolveLft) fresh)
        (L.interp env) ((sig.interp env (site.selected.map env.resolveLft)).external fresh))
    (extract : LayoutExtract E L (site.inputs sig) T rest)
    (target : ⟨site.target, L, 1, demand⟩ ∈ C)
    (transfer : LayoutIncl (E.replace Substitution.weakenVal) (L.replace Substitution.weakenVal)
      (site.result sig :: rest.subst Substitution.weakenVal) demand) :
    (LayoutBodyJudgment.mk E L C T site.code).Valid GF :=
  fun env => Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.layout_call_valid_at
    sig site lent demand callable alive env (satisfies env) extract target transfer

/-- Layout F-call with syntax certificates for the specialized external
context, argument extraction, and continuation resource transfer. -/
theorem layout_call {E : Edges Γ} {L : LocalLifetimes Γ} {C : LayoutContinuations Γ}
    {T rest : LayoutResources Γ} (sig : CallSignature Γ m n) (site : LayoutCallSite Γ m n)
    (lent : List (LftTerm Γ)) (demand : LayoutResources (.val :: Γ))
    (callable : site.callee.hasty sig.type ∈ T)
    (alive : ∀ κ ∈ lent, LifetimeAlive E L κ)
    (certificate : sig.ExternalCertificate site.selected E L lent)
    (extract : LayoutExtract E L (site.inputs sig) T rest)
    (target : ⟨site.target, L, 1, demand⟩ ∈ C)
    (transfer : LayoutIncl (E.replace Substitution.weakenVal) (L.replace Substitution.weakenVal)
      (site.result sig :: rest.subst Substitution.weakenVal) demand) :
    (LayoutBodyJudgment.mk E L C T site.code).Valid GF :=
  layout_call_of_external_sat sig site lent demand callable alive certificate.interp extract target transfer

/-- Layout F-call at a valuation satisfying the declared free-slot metadata. -/
theorem layout_call_of_slots {E : Edges Γ} {L : LocalLifetimes Γ} {C : LayoutContinuations Γ}
    {T rest : LayoutResources Γ} {slots : SlotRequirements Γ}
    (sig : CallSignature Γ m n) (site : LayoutCallSite Γ m n)
    (lent : List (LftTerm Γ)) (demand : LayoutResources (.val :: Γ))
    (callable : site.callee.hasty sig.type ∈ T)
    (alive : ∀ κ ∈ lent, LifetimeAlive E L κ)
    (certificate : sig.ExternalCertificate site.selected E L lent slots)
    (extract : LayoutExtract E L (site.inputs sig) T rest)
    (target : ⟨site.target, L, 1, demand⟩ ∈ C)
    (transfer : LayoutIncl (E.replace Substitution.weakenVal) (L.replace Substitution.weakenVal)
      (site.result sig :: rest.subst Substitution.weakenVal) demand)
    (env : Env GF Γ) (valid : slots.Valid env) :
    ⊢ (LayoutBodyJudgment.mk E L C T site.code).at env :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.layout_call_valid_at
    sig site lent demand callable alive env (certificate.interp_of_slots env valid) extract target transfer

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort
