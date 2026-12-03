module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.RecursiveType.Thms

@[expose] public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing

open Iris Lifetime Packed

/-- A recursive body with one self binder and finitely many outer
parameters. A data subtree uses the original single-self grammar. -/
inductive ParametricRecursiveBody (α : Type) (arity : Nat) where
  | data (body : RecursiveBody α)
  | parameter (slot : Fin arity)
  | owned (allocation : Nat) (body : ParametricRecursiveBody α arity)
  | unique (lifetime : α) (body : ParametricRecursiveBody α arity)
  | shared (lifetime : α) (body : ParametricRecursiveBody α arity)
  | product (fields : List (ParametricRecursiveBody α arity))
  | sum (variants : List (ParametricRecursiveBody α arity))

namespace ParametricRecursiveBody

variable {α β : Type} {arity : Nat}

def self : ParametricRecursiveBody α arity := .data .self

mutual
  def mapLifetime (f : α → β) : ParametricRecursiveBody α arity → ParametricRecursiveBody β arity
    | .data body => .data (body.mapLifetime f)
    | .parameter slot => .parameter slot
    | .owned size body => .owned size (body.mapLifetime f)
    | .unique κ body => .unique (f κ) (body.mapLifetime f)
    | .shared κ body => .shared (f κ) (body.mapLifetime f)
    | .product fields => .product (mapLifetimes f fields)
    | .sum variants => .sum (mapLifetimes f variants)

  def mapLifetimes (f : α → β) : List (ParametricRecursiveBody α arity) → List (ParametricRecursiveBody β arity)
    | [] => []
    | ty :: rest => ty.mapLifetime f :: mapLifetimes f rest
end

mutual
  /-- Guardedness checks occurrences of self. An outer parameter is
  constant in self and may occur outside any pointer. -/
  inductive Guarded : ParametricRecursiveBody α arity → Prop where
    | data {body : RecursiveBody α} : body.Guarded → Guarded (.data body)
    | parameter (slot : Fin arity) : Guarded (.parameter slot)
    | owned (allocation : Nat) (body : ParametricRecursiveBody α arity) : Guarded (.owned allocation body)
    | unique (κ : α) (body : ParametricRecursiveBody α arity) : Guarded (.unique κ body)
    | shared (κ : α) (body : ParametricRecursiveBody α arity) : Guarded (.shared κ body)
    | product {fields} : GuardedList fields → Guarded (.product fields)
    | sum {variants} : GuardedList variants → Guarded (.sum variants)

  inductive GuardedList : List (ParametricRecursiveBody α arity) → Prop where
    | nil : GuardedList []
    | cons {head tail} : Guarded head → GuardedList tail → GuardedList (head :: tail)
end

theorem Guarded.self_rejected : ¬ Guarded (self : ParametricRecursiveBody α arity)
  | .data guard => RecursiveBody.Guarded.self_rejected guard

mutual
  def width (parameters : Fin arity → Nat) (selfWidth : Nat) : ParametricRecursiveBody α arity → Nat
    | .data body => body.width selfWidth
    | .parameter slot => parameters slot
    | .owned .. | .unique .. | .shared .. => 1
    | .product fields => (widths parameters selfWidth fields).sum
    | .sum variants => 1 + (widths parameters selfWidth variants).foldr max 0

  def widths (parameters : Fin arity → Nat) (selfWidth : Nat) : List (ParametricRecursiveBody α arity) → List Nat
    | [] => []
    | ty :: rest => width parameters selfWidth ty :: widths parameters selfWidth rest
end

open RecursiveBody (Requirements)

mutual
  def requirements (parameters : Fin arity → Requirements α) (selfReq : Requirements α) :
      ParametricRecursiveBody α arity → Requirements α
    | .data body => body.requirements selfReq
    | .parameter slot => parameters slot
    | .owned _ body => requirements parameters selfReq body
    | .unique κ body | .shared κ body =>
      let inside := requirements parameters selfReq body
      ⟨[κ], inside.external ++ inside.lifetimes.map (κ, ·)⟩
    | .product fields | .sum fields => requirementsList parameters selfReq fields

  def requirementsList (parameters : Fin arity → Requirements α) (selfReq : Requirements α) :
      List (ParametricRecursiveBody α arity) → Requirements α
    | [] => ⟨[], []⟩
    | ty :: rest =>
      let first := requirements parameters selfReq ty
      let tail := requirementsList parameters selfReq rest
      ⟨first.lifetimes ++ tail.lifetimes, first.external ++ tail.external⟩
end

/-- Compute the same two passes as frozen `type_fixpoint_wf`, with the
outer parameter metadata held fixed on both passes. -/
def fixedRequirements (body : ParametricRecursiveBody α arity) (parameters : Fin arity → Requirements α) :
    Requirements α :=
  let lifetimes := (body.requirements parameters ⟨[], []⟩).lifetimes
  ⟨lifetimes, (body.requirements parameters ⟨lifetimes, []⟩).external⟩

variable {GF : BundledGFunctors} [TypeG GF]

mutual
  noncomputable def interp (parameters : Fin arity → PackedType GF) (selfTy : PackedType GF) :
      ParametricRecursiveBody Lft arity → PackedType GF
    | .data body => body.interp selfTy
    | .parameter slot => parameters slot
    | .owned size body => Shared.OwnedPointer.packedOwnPtr size (interp parameters selfTy body)
    | .unique κ body => Shared.UniqueRef.packedUniqueRef κ (interp parameters selfTy body)
    | .shared κ body => sharedRef κ (interp parameters selfTy body)
    | .product fields => packedProduct (interpList parameters selfTy fields)
    | .sum variants => packedSum (interpList parameters selfTy variants)

  noncomputable def interpList (parameters : Fin arity → PackedType GF) (selfTy : PackedType GF) :
      List (ParametricRecursiveBody Lft arity) → List (PackedType GF)
    | [] => []
    | ty :: rest => interp parameters selfTy ty :: interpList parameters selfTy rest
end

def interpWf (body : ParametricRecursiveBody Lft arity) {parameters : Fin arity → PackedType GF}
    (parameterWf : ∀ i, TyWf (parameters i)) {selfTy : PackedType GF} (selfWf : TyWf selfTy) :
    TyWf (interp parameters selfTy body) :=
  let req := body.requirements (fun i => ⟨(parameterWf i).lfts, (parameterWf i).wfE⟩)
    ⟨selfWf.lfts, selfWf.wfE⟩
  ⟨req.lifetimes, req.external⟩

end ParametricRecursiveBody

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing
