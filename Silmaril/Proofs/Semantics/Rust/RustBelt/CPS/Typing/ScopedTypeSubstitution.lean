module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.ScopedType.Substitution.Defs

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing

open Silmaril.Semantics.Rust.RustBelt
open CPS CPS.Typing Iris Lifetime Packed
open CPS.Typing.OwnedDerivation (LifetimeRef)

theorem resolve_subst {source target : Nat} (σ : LifetimeSubstitution source target)
    (env : Vector Lft target) (ref : LifetimeRef source) :
    (σ.apply ref).resolve env = ref.resolve (σ.environment env) := by
  cases ref with
  | fixed => rfl
  | bound i => simp [LifetimeSubstitution.apply, LifetimeRef.resolve, LifetimeSubstitution.environment]

theorem environment_lift {source target binders : Nat} (σ : LifetimeSubstitution source target)
    (env : Vector Lft target) (locals : Vector Lft binders) :
    (σ.lift binders).environment (env ++ locals) = σ.environment env ++ locals := by
  apply Vector.ext
  intro i hi
  by_cases ambient : i < source
  · rw [Vector.getElem_append_left ambient]
    simp only [LifetimeSubstitution.environment, Vector.getElem_ofFn, LifetimeSubstitution.lift, dite_eq_left ambient]
    cases h : σ ⟨i, ambient⟩ with
    | fixed κ => rfl
    | bound j => exact Vector.getElem_append_left j.isLt
  · rw [Vector.getElem_append_right hi (by omega)]
    simp only [LifetimeSubstitution.environment, Vector.getElem_ofFn, LifetimeSubstitution.lift, dite_eq_right ambient]
    change (env ++ locals)[target + (i - source)] = locals[i - source]
    rw [Vector.getElem_append_right (by omega : target + (i - source) < target + binders)
      (by omega : target ≤ target + (i - source))]
    simp only [Nat.add_sub_cancel_left]

mutual
  private theorem data_lifetime_map_comp {α β γ : Type} (f : α → β) (g : β → γ) (body : RecursiveBody α) :
      (body.mapLifetime f).mapLifetime g = body.mapLifetime (g ∘ f) := by
    cases body with
    | self | unit | integer | boolean => rfl
    | owned _ body | unique _ body | shared _ body =>
      simp only [RecursiveBody.mapLifetime, data_lifetime_map_comp f g body, Function.comp_apply]
    | product fields | sum fields =>
      simp only [RecursiveBody.mapLifetime, data_lifetimes_map_comp f g fields]

  private theorem data_lifetimes_map_comp {α β γ : Type} (f : α → β) (g : β → γ) (fields : List (RecursiveBody α)) :
      RecursiveBody.mapLifetimes g (RecursiveBody.mapLifetimes f fields) = RecursiveBody.mapLifetimes (g ∘ f) fields := by
    cases fields with
    | nil => rfl
    | cons ty rest =>
      simp only [RecursiveBody.mapLifetimes, data_lifetime_map_comp f g ty, data_lifetimes_map_comp f g rest]
end

private theorem resolved_data_subst {source target : Nat} (σ : LifetimeSubstitution source target)
    (env : Vector Lft target) (body : RecursiveBody (LifetimeRef source)) :
    (body.mapLifetime σ.apply).mapLifetime (LifetimeRef.resolve env) =
      body.mapLifetime (LifetimeRef.resolve (σ.environment env)) := by
  rw [data_lifetime_map_comp]
  exact congrArg (fun f => body.mapLifetime f) (funext (resolve_subst σ env))

theorem scoped_requirements_subst {source target : Nat} (σ : LifetimeSubstitution source target)
    (env : Vector Lft target) (metadata : TypeRequirements) (ty : ScopedType source) :
    (ty.subst σ).requirements env metadata = ty.requirements (σ.environment env) metadata := by
  cases ty with
  | data body =>
    simp only [ScopedType.subst, ScopedType.requirements, resolved_data_subst σ env body]
  | function => rfl

theorem scoped_arguments_requirements_subst {source target arity : Nat} (σ : LifetimeSubstitution source target)
    (env : Vector Lft target) (metadata : TypeRequirements) (args : ScopedArguments source arity) :
    (args.subst σ).requirements env metadata = args.requirements (σ.environment env) metadata := by
  cases args with
  | nil => rfl
  | push args ty =>
    simp only [ScopedArguments.subst, ScopedArguments.requirements, scoped_requirements_subst,
      scoped_arguments_requirements_subst σ env metadata args]

theorem scoped_external_subst {source target arity : Nat} (σ : LifetimeSubstitution source target)
    (env : Vector Lft target) (metadata : TypeRequirements) (args : ScopedArguments source arity)
    (result : ScopedType source) (edges : List (LifetimeRef source × LifetimeRef source)) (call : Lft) :
    scopedFunctionExternal env metadata (args.subst σ) (result.subst σ) (σ.edges edges) call =
      scopedFunctionExternal (σ.environment env) metadata args result edges call := by
  simp only [scopedFunctionExternal, LifetimeSubstitution.edges, List.map_map, Function.comp_def,
    scoped_arguments_requirements_subst, scoped_requirements_subst, resolve_subst]

variable {GF : BundledGFunctors} [TypeG GF]

private def TypeCommutes {source : Nat} (ty : ScopedType source) : Prop :=
  ∀ {target : Nat} (σ : LifetimeSubstitution source target) (env : Vector Lft target)
    (metadata : TypeRequirements) (self : PackedType GF),
    (ty.subst σ).interp env metadata self = ty.interp (σ.environment env) metadata self

private def ArgumentsCommute {source arity : Nat} (args : ScopedArguments source arity) : Prop :=
  ∀ {target : Nat} (σ : LifetimeSubstitution source target) (env : Vector Lft target)
    (metadata : TypeRequirements) (self : PackedType GF),
    (args.subst σ).interp env metadata self = args.interp (σ.environment env) metadata self

private theorem interpretation_commutes :
    (∀ {source} (ty : ScopedType source), TypeCommutes (GF := GF) ty) ∧
    (∀ {source arity} (args : ScopedArguments source arity), ArgumentsCommute (GF := GF) args) := by
  have data {source} (body : RecursiveBody (LifetimeRef source)) : TypeCommutes (GF := GF) (.data body) := by
    intro _ σ env metadata self
    simp only [ScopedType.subst, ScopedType.interp, resolved_data_subst]
  have function {source arity} (binders : Nat) (args : ScopedArguments (source + binders) arity)
      (result : ScopedType (source + binders)) (edges : List (LifetimeRef (source + binders) × LifetimeRef (source + binders)))
      (ihArgs : ArgumentsCommute (GF := GF) args) (ihResult : TypeCommutes (GF := GF) result) :
      TypeCommutes (GF := GF) (.function binders args result edges) := by
    intro _ σ env metadata self
    simp only [ScopedType.subst, ScopedType.interp]
    apply congrArg (fun fp : Vector Lft binders → FunctionParams GF arity => packedFunction fp)
    funext locals
    rw [ihArgs, ihResult]
    have equalExternal := funext (scoped_external_subst (σ.lift binders) (env ++ locals) metadata args result edges)
    rw [equalExternal, environment_lift]
  have empty {source} : ArgumentsCommute (GF := GF) (.nil (scope := source)) := by
    intro _ _ _ _ _
    rfl
  have push {source arity} (args : ScopedArguments source arity) (ty : ScopedType source)
      (ihArgs : ArgumentsCommute (GF := GF) args) (ihType : TypeCommutes (GF := GF) ty) :
      ArgumentsCommute (GF := GF) (.push args ty) := by
    intro _ σ env metadata self
    simp only [ScopedArguments.subst, ScopedArguments.interp, ihArgs σ env metadata self, ihType σ env metadata self]
  exact ⟨ScopedType.rec (motive_1 := fun _ => TypeCommutes (GF := GF))
      (motive_2 := fun _ _ => ArgumentsCommute (GF := GF)) data function empty push,
    ScopedArguments.rec (motive_1 := fun _ => TypeCommutes (GF := GF))
      (motive_2 := fun _ _ => ArgumentsCommute (GF := GF)) data function empty push⟩

theorem scoped_interp_subst {source target : Nat} (ty : ScopedType source)
    (σ : LifetimeSubstitution source target) (env : Vector Lft target) (metadata : TypeRequirements)
    (self : PackedType GF) :
    (ty.subst σ).interp env metadata self = ty.interp (σ.environment env) metadata self :=
  (interpretation_commutes (GF := GF)).1 ty σ env metadata self

theorem scoped_arguments_interp_subst {source target arity : Nat} (args : ScopedArguments source arity)
    (σ : LifetimeSubstitution source target) (env : Vector Lft target) (metadata : TypeRequirements)
    (self : PackedType GF) :
    (args.subst σ).interp env metadata self = args.interp (σ.environment env) metadata self :=
  (interpretation_commutes (GF := GF)).2 args σ env metadata self

theorem recursive_callable_close_environment {n : Nat} (signature : RecursiveCallable n)
    (selected : Vector Lft signature.binders) :
    (signature.close selected).environment #v[] = signature.ambient ++ selected := by
  apply Vector.ext
  intro i hi
  simp only [LifetimeSubstitution.environment, Vector.getElem_ofFn, RecursiveCallable.close, LifetimeRef.resolve]
  rfl

theorem recursive_callable_declared_at {n : Nat} (signature : RecursiveCallable n)
    (selected : Vector Lft signature.binders) :
    signature.declaredAt selected = signature.declared.map (fun (short, long) =>
      (short.resolve (signature.ambient ++ selected), long.resolve (signature.ambient ++ selected))) := by
  simp only [RecursiveCallable.declaredAt, LifetimeSubstitution.edges, List.map_map, Function.comp_def,
    resolve_subst, recursive_callable_close_environment]

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing
