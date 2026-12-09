module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.RecursiveType.Defs

import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.PackedType.Recursive.Constructors.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.PackedType.Recursive.Thms

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.RecursiveBody

open Silmaril.Semantics.Rust.RustBelt
open CPS CPS.Typing CPS.Typing.Packed
open Iris Iris.OFE
open CPS.Typing.RecursiveBody

variable {GF : BundledGFunctors} [TypeG GF]

theorem mapLifetime_guarded {α β : Type} (f : α → β) {body : RecursiveBody α}
    (guard : body.Guarded) : (body.mapLifetime f).Guarded := by
  refine Guarded.rec (motive_1 := fun ty _ => (ty.mapLifetime f).Guarded)
    (motive_2 := fun types _ => GuardedList (mapLifetimes f types))
    .unit .integer .boolean (fun n ty => .owned n (ty.mapLifetime f))
    (fun κ ty => .unique (f κ) (ty.mapLifetime f))
    (fun κ ty => .shared (f κ) (ty.mapLifetime f)) ?_ ?_ .nil ?_ guard
  · exact fun _ h => .product h
  · exact fun _ h => .sum h
  · exact fun _ _ head tail => .cons head tail

mutual
  theorem mapLifetime_comp {α β γ : Type} (f : α → β) (g : β → γ) (body : RecursiveBody α) :
      (body.mapLifetime f).mapLifetime g = body.mapLifetime (g ∘ f) := by
    cases body with
    | self | unit | integer | boolean => rfl
    | owned _ ty | unique _ ty | shared _ ty =>
      simp only [mapLifetime, mapLifetime_comp f g ty, Function.comp_apply]
    | product fields | sum fields =>
      simp only [mapLifetime, mapLifetimes_comp f g fields]

  private theorem mapLifetimes_comp {α β γ : Type} (f : α → β) (g : β → γ)
      (fields : List (RecursiveBody α)) :
      mapLifetimes g (mapLifetimes f fields) = mapLifetimes (g ∘ f) fields := by
    cases fields with
    | nil => rfl
    | cons ty rest =>
      simp only [mapLifetimes, mapLifetime_comp f g ty, mapLifetimes_comp f g rest]
end

mutual
  theorem requirements_map {α β : Type} (f : α → β)
    (self : Requirements α) (body : RecursiveBody α) :
      (body.requirements self).map f = (body.mapLifetime f).requirements (self.map f) := by
    cases body with
    | self | unit | integer | boolean => rfl
    | owned _ body => exact requirements_map f self body
    | unique κ body | shared κ body =>
      simp only [requirements, mapLifetime]
      rw [← requirements_map f self body]
      simp only [Requirements.map, List.map_append, List.map_map, Function.comp_def, List.map_cons, List.map_nil]
    | product fields | sum fields => exact requirements_list_map f self fields
  termination_by structural body

  private theorem requirements_list_map {α β : Type} (f : α → β)
    (self : Requirements α) (fields : List (RecursiveBody α)) :
      (requirementsList self fields).map f =
        requirementsList (self.map f) (mapLifetimes f fields) := by
    cases fields with
    | nil => rfl
    | cons head tail =>
      simp only [requirementsList, mapLifetimes]
      rw [← requirements_map f self head, ← requirements_list_map f self tail]
      simp only [Requirements.map, List.map_append]
  termination_by structural fields
end

theorem fixed_requirements_map {α β : Type} (f : α → β)
    (body : RecursiveBody α) :
    body.fixedRequirements.map f = (body.mapLifetime f).fixedRequirements := by
  let lifetimes := (body.requirements ⟨[], []⟩).lifetimes
  have support : ((body.mapLifetime f).requirements ⟨[], []⟩).lifetimes = lifetimes.map f :=
    (congrArg Requirements.lifetimes (requirements_map f ⟨[], []⟩ body)).symm
  unfold fixedRequirements
  rw [support]
  exact congrArg (Requirements.mk (lifetimes.map f))
    (congrArg Requirements.external (requirements_map f ⟨lifetimes, []⟩ body))

mutual
  theorem interp_width (body : RecursiveBody) (self : PackedType GF) :
      (body.interp self).size = body.width self.size := by
    cases body with
    | self | unit | integer | boolean | owned | unique | shared => rfl
    | product fields =>
      rw [interp, packed_product_size, interp_widths]
      rfl
    | sum variants =>
      change 1 + sumPayloadSize (interpList self variants) = 1 + (widths self.size variants).foldr max 0
      unfold sumPayloadSize
      rw [← List.foldr_map, interp_widths]

  private theorem interp_widths (types : List RecursiveBody) (self : PackedType GF) :
      (interpList self types).map PackedType.size = widths self.size types := by
    cases types with
    | nil => rfl
    | cons ty types =>
      simp only [interpList, List.map_cons, widths, interp_width ty self, interp_widths types self]
end

private theorem type_later_map {T : PackedType GF → PackedType GF} (ne : TypeNonExpansive T)
    {n : Nat} {a b : PackedType GF} (near : typeDist2Later n a b) :
    typeDist2Later n (T a) (T b) := by
  cases n with
  | zero => trivial
  | succ n => exact ne n near

mutual
  theorem interp_nonexpansive (body : RecursiveBody) :
      TypeNonExpansive (fun self : PackedType GF => body.interp self) := by
    intro n a b near
    cases body with
    | self => exact near
    | unit | integer | boolean => exact dist_typeDist2 .rfl
    | owned allocation ty =>
      exact type_contractive_type_ne (own_ptr_type_contractive allocation) n (interp_nonexpansive ty n near)
    | unique κ ty =>
      exact type_contractive_type_ne (uniq_ref_type_contractive κ) n (interp_nonexpansive ty n near)
    | shared κ ty =>
      exact type_contractive_type_ne (shr_type_contractive κ) n (interp_nonexpansive ty n near)
    | product fields => exact product_type_dist (interp_list_dist fields near)
    | sum variants => exact sum_type_dist (interp_list_dist variants near)

  private theorem interp_list_dist (types : List RecursiveBody) {n : Nat} {a b : PackedType GF}
      (near : typeDist2 n a b) : List.Forall₂ (typeDist2 n) (interpList a types) (interpList b types) := by
    cases types with
    | nil => exact .nil
    | cons ty types => exact .cons (interp_nonexpansive ty n near) (interp_list_dist types near)
end

theorem interp_contractive {body : RecursiveBody} (guarded : body.Guarded) :
    TypeContractive (fun self : PackedType GF => body.interp self) := by
  refine Guarded.rec (motive_1 := fun ty _ => TypeContractive (fun self : PackedType GF => ty.interp self))
    (motive_2 := fun types _ => ∀ n {a b : PackedType GF}, typeDist2Later n a b →
      List.Forall₂ (typeDist2 n) (interpList a types) (interpList b types))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ guarded
  · intro _ _ _ _
    exact dist_typeDist2 .rfl
  · intro _ _ _ _
    exact dist_typeDist2 .rfl
  · intro _ _ _ _
    exact dist_typeDist2 .rfl
  · intro n ty index a b near
    exact own_ptr_type_contractive n index (type_later_map (interp_nonexpansive ty) near)
  · intro κ ty index a b near
    exact uniq_ref_type_contractive κ index (type_later_map (interp_nonexpansive ty) near)
  · intro κ ty index a b near
    exact shr_type_contractive κ index (type_later_map (interp_nonexpansive ty) near)
  · intro _ _ fields n a b near
    exact product_type_dist (fields n near)
  · intro _ _ variants n a b near
    exact sum_type_dist (variants n near)
  · intro _ _ _ _
    exact .nil
  · intro _ _ _ _ head tail n a b near
    exact .cons (head n near) (tail n near)

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.RecursiveBody
