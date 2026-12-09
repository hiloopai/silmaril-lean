module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Substitution.Thms

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort

open Iris Packed

variable {GF : BundledGFunctors} [TypeG GF]
variable {Γ : List VarSort} {arity : Nat}

/-- The distinguished type slot is the only argument of the recursive
self function. Its outer lifetimes and parameter types are fixed by `env`. -/
theorem recursiveBodyAt_contractive (body : ParametricRecursiveBody (LftTerm Γ) arity)
    (guard : body.Guarded) (parameters : Types Γ arity) (env : Env GF Γ) :
    TypeContractive (fun self =>
      (recursiveBodyAt body parameters (env.extend (s := .type) (.withoutRequirements self))).ty) :=
  ParametricRecursiveBody.interp_contractive (ParametricRecursiveBody.mapLifetime_guarded env.resolveLft guard)
    (fun i => ((parameters.interp env).get i).ty)

/-- Unfolding instantiates the nearest type slot with the recursive type.
The two-pass well-formedness metadata is tracked separately from this
equality of packed types. -/
theorem Ty.recursiveOpen_unfold (body : ParametricRecursiveBody (LftTerm Γ) arity)
    (guard : body.Guarded) (parameters : Types Γ arity) (env : Env GF Γ) :
    let fixed := (Ty.recursiveOpen body guard parameters).interp env
    fixed.ty = (recursiveBodyAt body parameters (env.extend (s := .type) fixed)).ty :=
  ParametricRecursiveBody.fixed_unfold (body.mapLifetime env.resolveLft)
    (ParametricRecursiveBody.mapLifetime_guarded _ guard) (fun i => ((parameters.interp env).get i).ty)

/-- Frozen contextual `T-rec-unfold` for the resolved ambient valuation. -/
theorem Ty.recursiveOpen_unfold_eqtype (E : ExternalCtx) (L : LocalCtx)
    (body : ParametricRecursiveBody (LftTerm Γ) arity) (guard : body.Guarded)
    (parameters : Types Γ arity) (env : Env GF Γ) :
    let fixed := (Ty.recursiveOpen body guard parameters).interp env
    eqtype E L fixed.ty (recursiveBodyAt body parameters (env.extend (s := .type) fixed)).ty :=
  ParametricRecursiveBody.fixed_unfold_eqtype E L (body.mapLifetime env.resolveLft)
    (ParametricRecursiveBody.mapLifetime_guarded _ guard) (fun i => ((parameters.interp env).get i).ty)

theorem Ty.recursiveOpen_width (body : ParametricRecursiveBody (LftTerm Γ) arity)
    (guard : body.Guarded) (parameters : Types Γ arity) (env : Env GF Γ) :
    ((Ty.recursiveOpen body guard parameters).interp env).ty.size =
      (body.mapLifetime env.resolveLft).width (fun i => ((parameters.interp env).get i).ty.size) 1 :=
  ParametricRecursiveBody.fixed_width (body.mapLifetime env.resolveLft)
    (ParametricRecursiveBody.mapLifetime_guarded _ guard) (fun i => ((parameters.interp env).get i).ty)

theorem Ty.recursiveOpen_wf (body : ParametricRecursiveBody (LftTerm Γ) arity)
    (guard : body.Guarded) (parameters : Types Γ arity) (env : Env GF Γ) :
    ((Ty.recursiveOpen body guard parameters).interp env).wf =
      (body.mapLifetime env.resolveLft).fixedWf
        (ParametricRecursiveBody.mapLifetime_guarded _ guard) (fun i => ((parameters.interp env).get i).wf) :=
  rfl

/-- An embedded single-self body recovers the existing recursive data
interpretation, including both passes of its lifetime metadata. -/
theorem Ty.recursiveOpen_data (body : RecursiveBody (LftTerm Γ)) (guard : body.Guarded)
    (parameters : Types Γ arity) (env : Env GF Γ) :
    (Ty.recursiveOpen (.data body) (.data guard) parameters).interp env =
      (Ty.recursiveData body guard).interp env :=
  congrArg (fun ty => TypeMeaning.mk ty (body.mapLifetime env.resolveLft).fixedRequirements)
    (ParametricRecursiveBody.fixed_data (body.mapLifetime env.resolveLft)
      (RecursiveBody.mapLifetime_guarded _ guard) (fun i => ((parameters.interp env).get i).ty))

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort
