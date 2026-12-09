module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.ScopedType.Defs

import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.RecursiveType.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Function.Contractive.Thms

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.ScopedType

open Silmaril.Semantics.Rust.RustBelt
open CPS CPS.Typing CPS.Typing.Packed Iris Iris.OFE Lifetime
open CPS.Typing.OwnedDerivation (LifetimeRef)

variable {GF : BundledGFunctors} [TypeG GF]

mutual
  private theorem mapped_width {α β : Type} (resolve : α → β) (ty : RecursiveBody α) (width : Nat) :
      (ty.mapLifetime resolve).width width = ty.width width := by
    cases ty with
    | self | unit | integer | boolean | owned | unique | shared => rfl
    | product fields | sum fields =>
      simp only [RecursiveBody.mapLifetime, RecursiveBody.width, mapped_widths resolve fields width]

  private theorem mapped_widths {α β : Type} (resolve : α → β) (fields : List (RecursiveBody α)) (width : Nat) :
      RecursiveBody.widths width (RecursiveBody.mapLifetimes resolve fields) = RecursiveBody.widths width fields := by
    cases fields with
    | nil => rfl
    | cons field fields =>
      simp only [RecursiveBody.mapLifetimes, RecursiveBody.widths, mapped_width resolve field width,
        mapped_widths resolve fields width]
end

theorem interp_width {scope : Nat} (ty : ScopedType scope) (env : Vector Lft scope)
    (metadata : TypeRequirements) (self : PackedType GF) :
    (ty.interp env metadata self).size = ty.width self.size := by
  cases ty with
  | data body =>
    rw [ScopedType.interp, RecursiveBody.interp_width, ScopedType.width, mapped_width]
  | function => rfl

private theorem mixed_symm {index : Nat} {a b : PackedType GF} (near : typeDist2 index a b) :
    typeDist2 index b a :=
  ⟨near.1.symm, fun tid vs step before => (near.2.1 tid vs step before).symm,
    fun κ tid l => (near.2.2 κ tid l).symm⟩

private theorem mixed_drop {index : Nat} {a b : PackedType GF} (near : typeDist2 index a b) :
    typeDist2Later index a b := by
  cases index with
  | zero => trivial
  | succ index => exact ⟨near.1, fun tid vs step before => near.2.1 tid vs step (by omega),
      fun κ tid l => (near.2.2 κ tid l).le (Nat.le_succ _)⟩

private def TypeDistance {scope : Nat} (ty : ScopedType scope) : Prop :=
  ∀ (env : Vector Lft scope) (metadata : TypeRequirements),
    TypeNonExpansive (fun self : PackedType GF => ty.interp env metadata self)

private def ArgumentDistance {scope arity : Nat} (args : ScopedArguments scope arity) : Prop :=
  ∀ (env : Vector Lft scope) (metadata : TypeRequirements) (index : Nat) {a b : PackedType GF},
    typeDist2 index a b →
      List.Forall₂ (typeDist2 index) (args.interp env metadata a).toList (args.interp env metadata b).toList

private theorem scoped_distances :
    (∀ {scope} (ty : ScopedType scope), TypeDistance (GF := GF) ty) ∧
    (∀ {scope arity} (args : ScopedArguments scope arity), ArgumentDistance (GF := GF) args) := by
  have data {scope} (body : RecursiveBody (LifetimeRef scope)) :
      TypeDistance (GF := GF) (.data body) :=
    fun env _ => RecursiveBody.interp_nonexpansive (body.mapLifetime (LifetimeRef.resolve env))
  have callable {scope arity} (binders : Nat) (args : ScopedArguments (scope + binders) arity)
      (result : ScopedType (scope + binders))
      (edges : List (LifetimeRef (scope + binders) × LifetimeRef (scope + binders)))
      (inputs : ArgumentDistance (GF := GF) args) (output : TypeDistance (GF := GF) result) :
      TypeDistance (GF := GF) (.function binders args result edges) := by
    intro env metadata index a b near
    simp only [ScopedType.interp]
    apply fn_type_contractive
    intro localLfts
    let extended := env ++ localLfts
    exact ⟨(inputs extended metadata index (mixed_symm near)).imp mixed_drop,
      mixed_drop (output extended metadata index near), fun _ => rfl⟩
  have empty {scope} : ArgumentDistance (GF := GF) (.nil (scope := scope)) := by
    intro env metadata index a b _
    simp only [ScopedArguments.interp, Vector.toList_empty]
    exact .nil
  have push {scope arity} (args : ScopedArguments scope arity) (ty : ScopedType scope)
      (earlier : ArgumentDistance (GF := GF) args) (last : TypeDistance (GF := GF) ty) :
      ArgumentDistance (GF := GF) (.push args ty) := by
    intro env metadata index a b near
    simp only [ScopedArguments.interp, Vector.toList_push]
    exact (earlier env metadata index near).append (.cons (last env metadata index near) .nil)
  exact ⟨ScopedType.rec (motive_1 := fun _ => TypeDistance (GF := GF))
      (motive_2 := fun _ _ => ArgumentDistance (GF := GF)) data callable empty push,
    ScopedArguments.rec (motive_1 := fun _ => TypeDistance (GF := GF))
      (motive_2 := fun _ _ => ArgumentDistance (GF := GF)) data callable empty push⟩

theorem interp_nonexpansive {scope : Nat} (ty : ScopedType scope) (env : Vector Lft scope)
    (metadata : TypeRequirements) : TypeNonExpansive (fun self : PackedType GF => ty.interp env metadata self) :=
  (scoped_distances (GF := GF)).1 ty env metadata

private theorem forall₂_true {α : Type} {left right : List α} (same : left.length = right.length) :
    List.Forall₂ (fun _ _ => True) left right := by
  induction left generalizing right with
  | nil =>
    have empty : right = [] := List.length_eq_zero_iff.mp same.symm
    cases empty
    exact .nil
  | cons _ rest ih =>
    cases right with
    | nil => simp at same
    | cons _ rest' => exact .cons trivial (ih (Nat.succ.inj same))

theorem function_contractive {scope arity : Nat} (binders : Nat)
    (args : ScopedArguments (scope + binders) arity) (result : ScopedType (scope + binders))
    (edges : List (LifetimeRef (scope + binders) × LifetimeRef (scope + binders)))
    (env : Vector Lft scope) (metadata : TypeRequirements) :
    TypeContractive (fun self : PackedType GF => (ScopedType.function binders args result edges).interp env metadata self) := by
  intro index a b near
  simp only [ScopedType.interp]
  apply fn_type_contractive
  intro localLfts
  let extended := env ++ localLfts
  cases index with
  | zero =>
    refine ⟨forall₂_true ?_, trivial, fun _ => rfl⟩
    simp
  | succ index =>
    exact ⟨(scoped_distances (GF := GF)).2 args extended metadata index (mixed_symm near),
      interp_nonexpansive result extended metadata index near, fun _ => rfl⟩

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.ScopedType
