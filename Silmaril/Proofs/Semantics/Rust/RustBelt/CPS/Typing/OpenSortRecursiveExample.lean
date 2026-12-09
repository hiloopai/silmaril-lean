module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Recursive.Example.Defs

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.RecursiveExample

open Silmaril.Semantics.Rust.RustBelt
open CPS CPS.Typing CPS.Typing.OpenSort CPS.Typing.OpenSort.RecursiveExample
open Iris Lifetime Packed
open Shared.UniqueRef (packedUniqueRef)

variable {GF : BundledGFunctors} [TypeG GF]
set_option backward.isDefEq.respectTransparency false

theorem unguarded_rejected :
    ¬ (ParametricRecursiveBody.product [.parameter 0, .self] :
      ParametricRecursiveBody (LftTerm Scope) 1).Guarded := by
  intro guard
  cases guard with
  | product fields =>
    cases fields with
    | cons _ tail =>
      cases tail with
      | cons self _ => exact ParametricRecursiveBody.Guarded.self_rejected self

theorem body_shape (κ : Lft) (outer self : TypeMeaning GF) :
    (recursiveBodyAt body parameters ((environment κ outer).extend (s := .type) self)).ty =
      packedProduct [outer.ty, packedUniqueRef κ self.ty] := rfl

theorem unfold_shape (κ : Lft) (outer : TypeMeaning GF) :
    let fixed := recursive.interp (environment κ outer)
    fixed.ty = packedProduct [outer.ty, packedUniqueRef κ fixed.ty] :=
  (Ty.recursiveOpen_unfold body guarded parameters (environment κ outer)).trans
    (body_shape κ outer (recursive.interp (environment κ outer)))

theorem open_width (κ : Lft) (outer : TypeMeaning GF) :
    (recursive.interp (environment κ outer)).ty.size = outer.ty.size + 1 :=
  Ty.recursiveOpen_width body guarded parameters (environment κ outer)

theorem open_requirements (κ : Lft) (outer : TypeMeaning GF) :
    (recursive.interp (environment κ outer)).requirements =
      ⟨outer.requirements.lifetimes ++ [κ],
        outer.requirements.external ++ (outer.requirements.lifetimes ++ [κ]).map (κ, ·)⟩ := by
  simp [recursive, Ty.interp, recursiveOpenMeaning, ParametricRecursiveBody.fixedRequirements,
    ParametricRecursiveBody.requirements, ParametricRecursiveBody.requirementsList,
    ParametricRecursiveBody.mapLifetime, ParametricRecursiveBody.mapLifetimes, ParametricRecursiveBody.self,
    body, RecursiveBody.mapLifetime, RecursiveBody.requirements]
  exact ⟨⟨rfl, rfl⟩, rfl⟩

private theorem specialized_environment (κ : Lft) (ty : Ty LifetimeScope) :
    Substitution.environment (specializeOuter ty) (lifetimeEnv (GF := GF) κ) =
      environment κ (ty.interp (lifetimeEnv κ)) := by
  apply congrArg (Env.mk (GF := GF) (Γ := Scope))
  funext s i
  cases i with
  | here => rfl
  | there i =>
    cases i with
    | here => rfl
    | there i => cases i

theorem specialized (κ : Lft) (ty : Ty LifetimeScope) :
    (recursive.subst (specializeOuter ty)).interp (lifetimeEnv (GF := GF) κ) =
      recursive.interp (environment κ (ty.interp (lifetimeEnv κ))) := by
  rw [Ty.interp_subst, specialized_environment]

theorem body_specialized (κ : Lft) (ty : Ty LifetimeScope) (self : TypeMeaning GF) :
    (recursiveBodyAt (body.mapLifetime (Atom.replace (specializeOuter ty)))
      (parameters.subst (specializeOuter ty)) ((lifetimeEnv κ).extend (s := .type) self)).ty =
      packedProduct [(ty.interp (lifetimeEnv κ)).ty, packedUniqueRef κ self.ty] := by
  rw [recursiveBodyAt_subst, Substitution.environment_lift (b := .type) (specializeOuter ty) (lifetimeEnv κ) self,
    specialized_environment, body_shape]

theorem boolean_width (κ : Lft) :
    (recursive.interp (environment κ (booleanOuter (GF := GF)))).ty.size = 2 :=
  open_width κ booleanOuter

theorem wider_width (κ : Lft) :
    (recursive.interp (environment κ (widerOuter (GF := GF) κ))).ty.size = 3 :=
  open_width κ (widerOuter κ)

theorem distinct_instances (κ : Lft) :
    (recursive.interp (environment κ (booleanOuter (GF := GF)))).ty ≠
      (recursive.interp (environment κ (widerOuter κ))).ty := by
  intro eq
  have sizes := congrArg PackedType.size eq
  rw [boolean_width, wider_width] at sizes
  contradiction

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.RecursiveExample
