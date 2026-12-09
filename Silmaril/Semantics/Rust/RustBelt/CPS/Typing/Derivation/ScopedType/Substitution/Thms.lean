module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.ScopedType.Substitution.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.ScopedType.Thms

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.ScopedTypeSubstitution

@[expose] public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing

open Iris Lifetime Packed
open OwnedDerivation (LifetimeRef)

theorem LifetimeSubstitution.resolve_apply {source target : Nat} (σ : LifetimeSubstitution source target)
    (env : Vector Lft target) (ref : LifetimeRef source) :
    (σ.apply ref).resolve env = ref.resolve (σ.environment env) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.resolve_subst σ env ref

theorem LifetimeSubstitution.environment_lift {source target binders : Nat}
    (σ : LifetimeSubstitution source target) (env : Vector Lft target) (locals : Vector Lft binders) :
    (σ.lift binders).environment (env ++ locals) = σ.environment env ++ locals :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.environment_lift σ env locals

theorem ScopedType.requirements_subst {source target : Nat} (σ : LifetimeSubstitution source target)
    (env : Vector Lft target) (metadata : TypeRequirements) (ty : ScopedType source) :
    (ty.subst σ).requirements env metadata = ty.requirements (σ.environment env) metadata :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.scoped_requirements_subst σ env metadata ty

theorem ScopedArguments.requirements_subst {source target arity : Nat} (σ : LifetimeSubstitution source target)
    (env : Vector Lft target) (metadata : TypeRequirements) (args : ScopedArguments source arity) :
    (args.subst σ).requirements env metadata = args.requirements (σ.environment env) metadata :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.scoped_arguments_requirements_subst σ env metadata args

theorem scopedFunctionExternal_subst {source target arity : Nat}
    (σ : LifetimeSubstitution source target) (env : Vector Lft target) (metadata : TypeRequirements)
    (args : ScopedArguments source arity) (result : ScopedType source)
    (edges : List (LifetimeRef source × LifetimeRef source)) (call : Lft) :
    scopedFunctionExternal env metadata (args.subst σ) (result.subst σ) (σ.edges edges) call =
      scopedFunctionExternal (σ.environment env) metadata args result edges call :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.scoped_external_subst σ env metadata args result edges call

variable {GF : BundledGFunctors} [TypeG GF]

/-- Substitution preserves the packed interpretation, including the external
context at every instantiation of a nested callable. -/
theorem ScopedType.interp_subst {source target : Nat} (ty : ScopedType source)
    (σ : LifetimeSubstitution source target) (env : Vector Lft target)
    (metadata : TypeRequirements) (self : PackedType GF) :
    (ty.subst σ).interp env metadata self = ty.interp (σ.environment env) metadata self :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.scoped_interp_subst ty σ env metadata self

theorem ScopedArguments.interp_subst {source target arity : Nat} (args : ScopedArguments source arity)
    (σ : LifetimeSubstitution source target) (env : Vector Lft target)
    (metadata : TypeRequirements) (self : PackedType GF) :
    (args.subst σ).interp env metadata self = args.interp (σ.environment env) metadata self :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.scoped_arguments_interp_subst args σ env metadata self

theorem ScopedType.interp_rename {source target : Nat} (ty : ScopedType source)
    (ρ : Fin source → Fin target) (env : Vector Lft target) (metadata : TypeRequirements)
    (self : PackedType GF) :
    (ty.subst (LifetimeSubstitution.rename ρ)).interp env metadata self =
      ty.interp (Vector.ofFn (fun i => env.get (ρ i))) metadata self :=
  ty.interp_subst (LifetimeSubstitution.rename ρ) env metadata self

theorem RecursiveCallable.close_environment {n : Nat} (signature : RecursiveCallable n)
    (selected : Vector Lft signature.binders) :
    (signature.close selected).environment #v[] = signature.ambient ++ selected :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.recursive_callable_close_environment signature selected

theorem RecursiveCallable.declaredAt_eq {n : Nat} (signature : RecursiveCallable n)
    (selected : Vector Lft signature.binders) :
    signature.declaredAt selected = signature.declared.map (fun (short, long) =>
      (short.resolve (signature.ambient ++ selected), long.resolve (signature.ambient ++ selected))) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.recursive_callable_declared_at signature selected

noncomputable def RecursiveCallable.interp {n : Nat} (signature : RecursiveCallable n) : PackedType GF :=
  ScopedType.fixedFunction signature.ambient signature.binders signature.inputs signature.result signature.declared

theorem RecursiveCallable.interp_width {n : Nat} (signature : RecursiveCallable n) :
    (signature.interp (GF := GF)).size = 1 :=
  ScopedType.fixedFunction_width signature.ambient signature.binders signature.inputs signature.result signature.declared

theorem RecursiveCallable.interp_unfold {n : Nat} (signature : RecursiveCallable n) :
    signature.interp (GF := GF) =
      (ScopedType.function signature.binders signature.inputs signature.result signature.declared).interp
        signature.ambient ⟨[], []⟩ signature.interp :=
  ScopedType.fixedFunction_unfold signature.ambient signature.binders signature.inputs signature.result signature.declared

noncomputable def ScopedPayload.interp (payload : ScopedPayload) : PackedType GF :=
  payload.type.interp #v[] ⟨[], []⟩ payload.head.interp

theorem ScopedPayload.interp_width (payload : ScopedPayload) :
    (payload.interp (GF := GF)).size = payload.width :=
  (payload.type.interp_width #v[] _ _).trans (congrArg (payload.type.width) payload.head.interp_width)

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing
