module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Layout.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Thms

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSortLayout

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort

open Iris Iris.BI

variable {Γ Δ : List VarSort}
variable {GF : BundledGFunctors} [TypeG GF]
local bi (IProp GF)

theorem LayoutWidth.interp_subst (width : LayoutWidth Γ) (σ : Substitution Γ Δ) (env : Env GF Δ) :
    (width.subst σ).interp env = width.interp (σ.environment env) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.layout_width_subst width σ env

theorem LayoutType.interp_subst (ty : LayoutType Γ) (σ : Substitution Γ Δ) (env : Env GF Δ) :
    (ty.subst σ).interp env = ty.interp (σ.environment env) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.layout_type_subst ty σ env

theorem LayoutResource.interp_subst (entry : LayoutResource Γ) (σ : Substitution Γ Δ) (env : Env GF Δ) :
    (entry.subst σ).interp env = entry.interp (σ.environment env) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.layout_resource_subst entry σ env

theorem LayoutResources.interp_subst (T : LayoutResources Γ) (σ : Substitution Γ Δ) (env : Env GF Δ) :
    (T.subst σ).interp env = T.interp (σ.environment env) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.layout_resources_subst T σ env

theorem LayoutContinuation.interp_subst (k : LayoutContinuation Γ) (σ : Substitution Γ Δ) (env : Env GF Δ) :
    (k.subst σ).interp env = k.interp (σ.environment env) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.layout_continuation_subst k σ env

theorem LayoutCode.interp_subst (code : LayoutCode Γ) (σ : Substitution Γ Δ) (env : Env GF Δ) :
    (code.subst σ).interp env = code.interp (σ.environment env) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.layout_code_subst code σ env

theorem LayoutCode.closed (code : LayoutCode Γ) (env : Env GF Γ) : (code.interp env).Closed [] :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.layout_code_closed code env

/-- Frame and compose source inclusions before executing a layout body. -/
theorem LayoutBodyJudgment.input_of (body : LayoutBodyJudgment Γ) (input : LayoutResources Γ)
    (incl : ∀ env : Env GF Γ, TypeCtxIncl (body.external.interp env) (body.localLifetimes.interp env)
      (input.interp env) (body.input.interp env)) (valid : body.Valid GF) :
    ({body with input}).Valid GF :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.layout_body_input body input incl valid

theorem LayoutBodyJudgment.at_subst (body : LayoutBodyJudgment Γ) (σ : Substitution Γ Δ) (env : Env GF Δ) :
    (body.subst σ).at env = body.at (σ.environment env) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.layout_body_subst body σ env

theorem LayoutBodyJudgment.Valid.subst {body : LayoutBodyJudgment Γ} (valid : body.Valid GF)
    (σ : Substitution Γ Δ) : (body.subst σ).Valid GF :=
  fun env => (body.at_subst σ env).symm ▸ valid (σ.environment env)

theorem LayoutPath.hasty_interp (path : LayoutPath Γ) (ty : Ty Γ) (env : Env GF Γ) :
    (path.hasty ty).interp env = .hasty (path.interp env) (ty.interp env).ty.own :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.layout_path_hasty_interp path ty env

theorem LayoutPath.hasty_subst (path : LayoutPath Γ) (ty : Ty Γ) (σ : Substitution Γ Δ) :
    (path.hasty ty).subst σ = (path.subst σ).hasty (ty.subst σ) := by
  rcases path with ⟨base, offset⟩
  cases offset <;> rfl

theorem LayoutBodyJudgment.Valid.instantiate {body : LayoutBodyJudgment Γ} (valid : body.Valid GF)
    (env : Env GF Γ) : ⊢ body.at env :=
  valid env

theorem LayoutInstructionJudgment.at_subst (instr : LayoutInstructionJudgment Γ) (σ : Substitution Γ Δ)
    (env : Env GF Δ) :
    (instr.subst σ).at env = instr.at (σ.environment env) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.layout_instruction_subst instr σ env

theorem LayoutInstructionJudgment.Valid.subst {instr : LayoutInstructionJudgment Γ} (valid : instr.Valid GF)
    (σ : Substitution Γ Δ) : (instr.subst σ).Valid GF :=
  fun env => (instr.at_subst σ env).symm ▸ valid (σ.environment env)

theorem LayoutInstructionJudgment.Valid.instantiate {instr : LayoutInstructionJudgment Γ}
    (valid : instr.Valid GF) (env : Env GF Γ) : ⊢ instr.at env :=
  valid env

/-- F-jump at an existing layout demand, instantiated by the actual
arguments at the continuation's entry lifetime context. -/
theorem layout_jump_values {E : Edges Γ} {C : LayoutContinuations Γ} {T : LayoutResources Γ}
    (target : LayoutContinuation Γ) (values : Vector (Val Γ) target.arity) (member : target ∈ C)
    (transfer : ∀ env : Env GF Γ,
      TypeCtxIncl (E.interp env) (target.entry.interp env) (T.interp env)
        (target.demand.interp (env.extendVals (values.map env.resolveVal)))) :
    (LayoutBodyJudgment.mk E target.entry C T (.jump target.target (values.map Path.root))).Valid GF :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.layout_jump_values target values member transfer

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort
