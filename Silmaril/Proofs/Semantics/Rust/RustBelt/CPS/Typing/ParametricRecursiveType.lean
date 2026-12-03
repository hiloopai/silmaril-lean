module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.RecursiveType.Parametric.Defs

import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.PackedType.Recursive.Constructors.Thms

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.ParametricRecursiveBody

open Silmaril.Semantics.Rust.RustBelt
open CPS CPS.Typing CPS.Typing.Packed CPS.Typing.ParametricRecursiveBody
open Iris Iris.OFE Lifetime

variable {GF : BundledGFunctors} [TypeG GF]
variable {α β γ : Type} {arity : Nat}

theorem map_lifetime_guarded (f : α → β) {body : ParametricRecursiveBody α arity} (guard : body.Guarded) :
    (body.mapLifetime f).Guarded := by
  refine Guarded.rec (motive_1 := fun ty _ => (ty.mapLifetime f).Guarded)
    (motive_2 := fun tys _ => GuardedList (mapLifetimes f tys))
    (fun {_} h => .data (RecursiveBody.mapLifetime_guarded f h)) .parameter
    (fun n ty => .owned n (ty.mapLifetime f))
    (fun κ ty => .unique (f κ) (ty.mapLifetime f)) (fun κ ty => .shared (f κ) (ty.mapLifetime f))
    (fun {_} _ h => .product h) (fun {_} _ h => .sum h) .nil
    (fun {_ _} _ _ head tail => .cons head tail) guard

mutual
  theorem map_lifetime_comp (f : α → β) (g : β → γ) (body : ParametricRecursiveBody α arity) :
      (body.mapLifetime f).mapLifetime g = body.mapLifetime (g ∘ f) := by
    cases body with
    | data body => simp only [mapLifetime, RecursiveBody.mapLifetime_comp]
    | parameter => rfl
    | owned _ ty | unique _ ty | shared _ ty =>
      simp only [mapLifetime, map_lifetime_comp f g ty, Function.comp_apply]
    | product fields | sum fields =>
      simp only [mapLifetime, map_lifetimes_comp f g fields]

  private theorem map_lifetimes_comp (f : α → β) (g : β → γ)
      (fields : List (ParametricRecursiveBody α arity)) :
      mapLifetimes g (mapLifetimes f fields) = mapLifetimes (g ∘ f) fields := by
    cases fields with
    | nil => rfl
    | cons ty rest =>
      simp only [mapLifetimes, map_lifetime_comp f g ty, map_lifetimes_comp f g rest]
end

mutual
  theorem requirements_map {α β : Type} {arity : Nat} (f : α → β)
    (parameters : Fin arity → RecursiveBody.Requirements α) (self : RecursiveBody.Requirements α) (body : ParametricRecursiveBody α arity) :
      (body.requirements parameters self).map f = (body.mapLifetime f).requirements (fun i => (parameters i).map f) (self.map f) := by
    cases body with
    | parameter => rfl
    | data body => exact RecursiveBody.requirements_map f self body
    | owned _ body => exact requirements_map f parameters self body
    | unique κ body | shared κ body =>
      simp only [requirements, mapLifetime]
      rw [← requirements_map f parameters self body]
      simp only [RecursiveBody.Requirements.map, List.map_append, List.map_map, Function.comp_def, List.map_cons, List.map_nil]
    | product fields | sum fields => exact requirements_list_map f parameters self fields
  termination_by structural body

  private theorem requirements_list_map {α β : Type} {arity : Nat} (f : α → β)
    (parameters : Fin arity → RecursiveBody.Requirements α) (self : RecursiveBody.Requirements α) (fields : List (ParametricRecursiveBody α arity)) :
      (requirementsList parameters self fields).map f =
        requirementsList (fun i => (parameters i).map f) (self.map f) (mapLifetimes f fields) := by
    cases fields with
    | nil => rfl
    | cons head tail =>
      simp only [requirementsList, mapLifetimes]
      rw [← requirements_map f parameters self head, ← requirements_list_map f parameters self tail]
      simp only [RecursiveBody.Requirements.map, List.map_append]
  termination_by structural fields
end

theorem fixed_requirements_map {α β : Type} {arity : Nat} (f : α → β)
    (parameters : Fin arity → RecursiveBody.Requirements α) (body : ParametricRecursiveBody α arity) :
    (body.fixedRequirements parameters).map f =
      (body.mapLifetime f).fixedRequirements (fun i => (parameters i).map f) := by
  let lifetimes := (body.requirements parameters ⟨[], []⟩).lifetimes
  have support : ((body.mapLifetime f).requirements (fun i => (parameters i).map f) ⟨[], []⟩).lifetimes = lifetimes.map f :=
    (congrArg RecursiveBody.Requirements.lifetimes (requirements_map f parameters ⟨[], []⟩ body)).symm
  unfold fixedRequirements
  rw [support]
  exact congrArg (RecursiveBody.Requirements.mk (lifetimes.map f))
    (congrArg RecursiveBody.Requirements.external (requirements_map f parameters ⟨lifetimes, []⟩ body))

mutual
  theorem interp_width (body : ParametricRecursiveBody Lft arity)
      (parameters : Fin arity → PackedType GF) (self : PackedType GF) :
      (interp parameters self body).size = body.width (fun i => (parameters i).size) self.size := by
    cases body with
    | data ty => exact ty.interp_width self
    | parameter | owned | unique | shared => rfl
    | product fields =>
      rw [interp, packed_product_size, interp_widths]
      rfl
    | sum variants =>
      change 1 + sumPayloadSize (interpList parameters self variants) =
        1 + (widths (fun i => (parameters i).size) self.size variants).foldr max 0
      unfold sumPayloadSize
      rw [← List.foldr_map, interp_widths]

  private theorem interp_widths (fields : List (ParametricRecursiveBody Lft arity))
      (parameters : Fin arity → PackedType GF) (self : PackedType GF) :
      (interpList parameters self fields).map PackedType.size =
        widths (fun i => (parameters i).size) self.size fields := by
    cases fields with
    | nil => rfl
    | cons ty rest =>
      simp only [interpList, List.map_cons, widths, interp_width ty parameters self,
        interp_widths rest parameters self]
end

private theorem lift_type_dist {T : PackedType GF → PackedType GF} (ne : TypeNonExpansive T)
    {n : Nat} {a b : PackedType GF} (near : typeDist2Later n a b) :
    typeDist2Later n (T a) (T b) := by
  cases n with
  | zero => trivial
  | succ n => exact ne n near

mutual
  theorem interp_nonexpansive (body : ParametricRecursiveBody Lft arity)
      (parameters : Fin arity → PackedType GF) : TypeNonExpansive (fun self => interp parameters self body) := by
    intro n a b near
    cases body with
    | data ty => exact ty.interp_nonexpansive n near
    | parameter => exact dist_typeDist2 .rfl
    | owned allocation ty =>
      exact type_contractive_type_ne (own_ptr_type_contractive allocation) n
        (interp_nonexpansive ty parameters n near)
    | unique κ ty =>
      exact type_contractive_type_ne (uniq_ref_type_contractive κ) n (interp_nonexpansive ty parameters n near)
    | shared κ ty =>
      exact type_contractive_type_ne (shr_type_contractive κ) n (interp_nonexpansive ty parameters n near)
    | product fields => exact product_type_dist (interp_list_dist fields parameters near)
    | sum variants => exact sum_type_dist (interp_list_dist variants parameters near)

  private theorem interp_list_dist (fields : List (ParametricRecursiveBody Lft arity))
      (parameters : Fin arity → PackedType GF) {n : Nat} {a b : PackedType GF} (near : typeDist2 n a b) :
      List.Forall₂ (typeDist2 n) (interpList parameters a fields) (interpList parameters b fields) := by
    cases fields with
    | nil => exact .nil
    | cons ty rest =>
      exact .cons (interp_nonexpansive ty parameters n near) (interp_list_dist rest parameters near)
end

theorem interp_contractive {body : ParametricRecursiveBody Lft arity} (guard : body.Guarded)
    (parameters : Fin arity → PackedType GF) : TypeContractive (fun self => interp parameters self body) := by
  refine Guarded.rec (motive_1 := fun ty _ => TypeContractive (fun self => interp parameters self ty))
    (motive_2 := fun tys _ => ∀ n {a b : PackedType GF}, typeDist2Later n a b →
      List.Forall₂ (typeDist2 n) (interpList parameters a tys) (interpList parameters b tys))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ guard
  · exact fun {_} h => RecursiveBody.interp_contractive h
  · intro _ _ _ _ _
    exact dist_typeDist2 .rfl
  · intro n ty index a b near
    exact own_ptr_type_contractive n index (lift_type_dist (interp_nonexpansive ty parameters) near)
  · intro κ ty index a b near
    exact uniq_ref_type_contractive κ index (lift_type_dist (interp_nonexpansive ty parameters) near)
  · intro κ ty index a b near
    exact shr_type_contractive κ index (lift_type_dist (interp_nonexpansive ty parameters) near)
  · intro _ _ fields n a b near
    exact product_type_dist (fields n near)
  · intro _ _ variants n a b near
    exact sum_type_dist (variants n near)
  · intro _ _ _ _
    exact .nil
  · intro _ _ _ _ head tail n a b near
    exact .cons (head n near) (tail n near)

theorem fixpoint_coherent (source target : PackedType GF → PackedType GF)
    (sourceGuard : TypeContractive source) (targetGuard : TypeContractive target)
    (same : ∀ self, source self = target self) :
    type_fixpoint source sourceGuard = type_fixpoint target targetGuard := by
  letI : Inhabited (PackedType GF) := ⟨boolPacked⟩
  letI : Contractive (Nat.repeat target 2) := type_2_contractive targetGuard
  exact fixpointK_unique 2 target
    ((type_fixpoint_unfold source sourceGuard).trans (same (type_fixpoint source sourceGuard)))

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.ParametricRecursiveBody
