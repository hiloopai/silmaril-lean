module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Substitution.Defs

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSortSubstitution

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort

open Iris Lifetime

variable {Γ Δ : List VarSort} {b : VarSort} {n : Nat}
variable {GF : BundledGFunctors} [TypeG GF]

theorem Renaming.environment_lift (ρ : Renaming Γ Δ) (env : Env GF Δ)
    (value : b.denote GF) :
    Renaming.environment (ρ.lift b) (env.extend value) = Env.extend (ρ.environment env) value :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.renaming_environment_lift ρ env value

theorem Renaming.environment_liftLfts (ρ : Renaming Γ Δ) (env : Env GF Δ)
    (locals : Vector Lft n) :
    Renaming.environment (ρ.liftLfts n) (env.extendLfts locals) = Env.extendLfts (ρ.environment env) locals :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.renaming_environment_liftLfts ρ env locals

theorem Ty.interp_rename (ty : Ty Γ) (ρ : Renaming Γ Δ) (env : Env GF Δ) :
    (ty.rename ρ).interp env = ty.interp (ρ.environment env) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.ty_interp_rename ty ρ env

theorem Types.interp_rename (tys : Types Γ n) (ρ : Renaming Γ Δ) (env : Env GF Δ) :
    (tys.rename ρ).interp env = tys.interp (ρ.environment env) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.types_interp_rename tys ρ env

/-- Extending the mixed environment leaves weakenings of existing types
unchanged, including their lifetime requirements. -/
theorem Ty.interp_weaken (ty : Ty Γ) (env : Env GF Γ) (value : b.denote GF) :
    (ty.rename (fun i => Var.there i)).interp (env.extend value) = ty.interp env :=
  ty.interp_rename (fun i => .there i) (env.extend value)

theorem Substitution.environment_lift (σ : Substitution Γ Δ) (env : Env GF Δ)
    (value : b.denote GF) :
    Substitution.environment (σ.lift b) (env.extend value) = Env.extend (σ.environment env) value :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.substitution_environment_lift σ env value

theorem Substitution.environment_liftLfts (σ : Substitution Γ Δ) (env : Env GF Δ)
    (locals : Vector Lft n) :
    Substitution.environment (σ.liftLfts n) (env.extendLfts locals) = Env.extendLfts (σ.environment env) locals :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.substitution_environment_liftLfts σ env locals

theorem Substitution.environment_single (term : Term Γ b) (env : Env GF Γ) :
    Substitution.environment (Substitution.single term) env = env.extend (Term.interp env b term) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.substitution_environment_single term env

theorem LftTerm.interp_subst (κ : LftTerm Γ) (σ : Substitution Γ Δ) (env : Env GF Δ) :
    env.resolveLft (κ.replace σ) = (σ.environment env).resolveLft κ :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.lft_interp_subst κ σ env

theorem Edges.interp_subst (edges : Edges Γ) (σ : Substitution Γ Δ) (env : Env GF Δ) :
    (edges.replace σ).interp env = edges.interp (σ.environment env) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.edges_interp_subst edges σ env

theorem LocalLifetimes.interp_subst (locals : LocalLifetimes Γ) (σ : Substitution Γ Δ)
    (env : Env GF Δ) :
    (locals.replace σ).interp env = locals.interp (σ.environment env) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.local_lifetimes_interp_subst locals σ env

/-- Interpret a simultaneous well-sorted substitution by evaluating its
images in the target environment. Equality includes type and metadata,
so this preserves generated function obligations as well as ownership. -/
theorem Ty.interp_subst (ty : Ty Γ) (σ : Substitution Γ Δ) (env : Env GF Δ) :
    (ty.subst σ).interp env = ty.interp (σ.environment env) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.ty_interp_subst ty σ env

theorem Ty.interp_instantiate (ty : Ty (b :: Γ)) (term : Term Γ b) (env : Env GF Γ) :
    (ty.subst (Substitution.single term)).interp env = ty.interp (env.extend (Term.interp env b term)) := by
  rw [ty.interp_subst, Substitution.environment_single term env]

theorem Types.interp_subst (tys : Types Γ n) (σ : Substitution Γ Δ) (env : Env GF Δ) :
    (tys.subst σ).interp env = tys.interp (σ.environment env) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.types_interp_subst tys σ env

/-- Reindex the outer types and lifetimes while keeping the nearest
recursive binder. The equality includes the metadata used by `FP_wf`. -/
theorem recursiveBodyAt_subst (body : ParametricRecursiveBody (LftTerm Γ) n)
    (parameters : Types Γ n) (σ : Substitution Γ Δ) (env : Env GF (.type :: Δ)) :
    recursiveBodyAt (body.mapLifetime (Atom.replace σ)) (parameters.subst σ) env =
      recursiveBodyAt body parameters (Substitution.environment (σ.lift .type) env) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.recursive_body_at_subst body parameters σ env

theorem recursiveBodyAt_rename (body : ParametricRecursiveBody (LftTerm Γ) n)
    (parameters : Types Γ n) (ρ : Renaming Γ Δ) (env : Env GF (.type :: Δ)) :
    recursiveBodyAt (body.mapLifetime (Atom.rename ρ)) (parameters.rename ρ) env =
      recursiveBodyAt body parameters (Renaming.environment (ρ.lift .type) env) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.recursive_body_at_rename body parameters ρ env

theorem Path.interp_subst (path : Path Γ) (σ : Substitution Γ Δ) (env : Env GF Δ) :
    (path.subst σ).interp env = path.interp (σ.environment env) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.path_interp_subst path σ env

theorem Resource.interp_subst (entry : Resource Γ) (σ : Substitution Γ Δ) (env : Env GF Δ) :
    (entry.subst σ).interp env = entry.interp (σ.environment env) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.resource_interp_subst entry σ env

theorem resources_interp_subst (entries : List (Resource Γ)) (σ : Substitution Γ Δ)
    (env : Env GF Δ) :
    (entries.map (Resource.subst σ)).map (Resource.interp env) =
      entries.map (Resource.interp (σ.environment env)) := by
  simp only [List.map_map, Function.comp_def, Resource.interp_subst]

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort
