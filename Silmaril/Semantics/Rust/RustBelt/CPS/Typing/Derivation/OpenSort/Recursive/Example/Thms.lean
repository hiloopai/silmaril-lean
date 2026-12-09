module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Recursive.Example.Defs

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSortRecursiveExample

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.RecursiveExample

open Iris Lifetime Packed
open Shared.UniqueRef (packedUniqueRef)

variable {GF : BundledGFunctors} [TypeG GF]

theorem unguarded_rejected :
    ¬ (ParametricRecursiveBody.product [.parameter 0, .self] :
      ParametricRecursiveBody (LftTerm Scope) 1).Guarded :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.RecursiveExample.unguarded_rejected

theorem unfold_shape (κ : Lft) (outer : TypeMeaning GF) :
    let fixed := recursive.interp (environment κ outer)
    fixed.ty = packedProduct [outer.ty, packedUniqueRef κ fixed.ty] :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.RecursiveExample.unfold_shape κ outer

theorem open_width (κ : Lft) (outer : TypeMeaning GF) :
    (recursive.interp (environment κ outer)).ty.size = outer.ty.size + 1 :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.RecursiveExample.open_width κ outer

theorem open_requirements (κ : Lft) (outer : TypeMeaning GF) :
    (recursive.interp (environment κ outer)).requirements =
      ⟨outer.requirements.lifetimes ++ [κ],
        outer.requirements.external ++ (outer.requirements.lifetimes ++ [κ]).map (κ, ·)⟩ :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.RecursiveExample.open_requirements κ outer

theorem specialized (κ : Lft) (ty : Ty LifetimeScope) :
    (recursive.subst (specializeOuter ty)).interp (lifetimeEnv (GF := GF) κ) =
      recursive.interp (environment κ (ty.interp (lifetimeEnv κ))) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.RecursiveExample.specialized κ ty

theorem body_specialized (κ : Lft) (ty : Ty LifetimeScope) (self : TypeMeaning GF) :
    (recursiveBodyAt (body.mapLifetime (Atom.replace (specializeOuter ty)))
      (parameters.subst (specializeOuter ty)) ((lifetimeEnv κ).extend (s := .type) self)).ty =
      packedProduct [(ty.interp (lifetimeEnv κ)).ty, packedUniqueRef κ self.ty] :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.RecursiveExample.body_specialized κ ty self

theorem boolean_width (κ : Lft) :
    (recursive.interp (environment κ (booleanOuter (GF := GF)))).ty.size = 2 :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.RecursiveExample.boolean_width κ

theorem wider_width (κ : Lft) :
    (recursive.interp (environment κ (widerOuter (GF := GF) κ))).ty.size = 3 :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.RecursiveExample.wider_width κ

/-- One guarded body, with equal ambient lifetimes, has different packed
types when its outer slot receives different types. -/
theorem distinct_instances (κ : Lft) :
    (recursive.interp (environment κ (booleanOuter (GF := GF)))).ty ≠
      (recursive.interp (environment κ (widerOuter κ))).ty :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.RecursiveExample.distinct_instances κ

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.RecursiveExample
