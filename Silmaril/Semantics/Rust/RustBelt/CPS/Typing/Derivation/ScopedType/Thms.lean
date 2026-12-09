module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.ScopedType.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.PackedType.Recursive.Thms

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.ScopedType

@[expose] public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.ScopedType

open Iris Lifetime Packed
open OwnedDerivation (LifetimeRef)

variable {GF : BundledGFunctors} [TypeG GF]

theorem interp_width {scope : Nat} (ty : ScopedType scope) (env : Vector Lft scope)
    (metadata : TypeRequirements) (self : PackedType GF) :
    (ty.interp env metadata self).size = ty.width self.size :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.ScopedType.interp_width ty env metadata self

theorem interp_nonexpansive {scope : Nat} (ty : ScopedType scope) (env : Vector Lft scope)
    (metadata : TypeRequirements) : TypeNonExpansive (fun self : PackedType GF => ty.interp env metadata self) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.ScopedType.interp_nonexpansive ty env metadata

/-- A function guards the type variable even when it appears directly
in an argument or result. The external context is computed from syntax
with the same lifetime selection and metadata on both approximants. -/
theorem function_contractive {scope arity : Nat} (binders : Nat)
    (args : ScopedArguments (scope + binders) arity) (result : ScopedType (scope + binders))
    (edges : List (LifetimeRef (scope + binders) × LifetimeRef (scope + binders)))
    (env : Vector Lft scope) (metadata : TypeRequirements) :
    TypeContractive (fun self : PackedType GF => (ScopedType.function binders args result edges).interp env metadata self) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.ScopedType.function_contractive binders args result edges env metadata

/-- A recursive signature whose outer constructor is a callable. The
recursive variable has empty lifetime metadata, as in frozen `fn_wf`. -/
noncomputable def fixedFunction {scope arity : Nat} (env : Vector Lft scope) (binders : Nat)
    (args : ScopedArguments (scope + binders) arity) (result : ScopedType (scope + binders))
    (edges : List (LifetimeRef (scope + binders) × LifetimeRef (scope + binders))) : PackedType GF :=
  type_fixpoint (fun self => (ScopedType.function binders args result edges).interp env ⟨[], []⟩ self)
    (function_contractive binders args result edges env ⟨[], []⟩)

theorem fixedFunction_unfold {scope arity : Nat} (env : Vector Lft scope) (binders : Nat)
    (args : ScopedArguments (scope + binders) arity) (result : ScopedType (scope + binders))
    (edges : List (LifetimeRef (scope + binders) × LifetimeRef (scope + binders))) :
    fixedFunction (GF := GF) env binders args result edges =
      (ScopedType.function binders args result edges).interp env ⟨[], []⟩ (fixedFunction env binders args result edges) :=
  type_fixpoint_unfold _ (function_contractive binders args result edges env ⟨[], []⟩)

/-- The frozen two-pass well-formedness construction gives the same empty
metadata used for the open type variable in a callable fixpoint. -/
noncomputable def fixedFunctionWf {scope arity : Nat} (env : Vector Lft scope) (binders : Nat)
    (args : ScopedArguments (scope + binders) arity) (result : ScopedType (scope + binders))
    (edges : List (LifetimeRef (scope + binders) × LifetimeRef (scope + binders))) :
    TyWf (fixedFunction (GF := GF) env binders args result edges) :=
  type_fixpoint_wf _ (function_contractive binders args result edges env ⟨[], []⟩)
    (fun _ _ => ⟨[], []⟩)

theorem fixedFunction_wf {scope arity : Nat} (env : Vector Lft scope) (binders : Nat)
    (args : ScopedArguments (scope + binders) arity) (result : ScopedType (scope + binders))
    (edges : List (LifetimeRef (scope + binders) × LifetimeRef (scope + binders))) :
    let wf := fixedFunctionWf (GF := GF) env binders args result edges
    wf.lfts = [] ∧ wf.wfE = [] :=
  ⟨rfl, rfl⟩

theorem fixedFunction_width {scope arity : Nat} (env : Vector Lft scope) (binders : Nat)
    (args : ScopedArguments (scope + binders) arity) (result : ScopedType (scope + binders))
    (edges : List (LifetimeRef (scope + binders) × LifetimeRef (scope + binders))) :
    (fixedFunction (GF := GF) env binders args result edges).size = 1 := by
  rw [fixedFunction_unfold env binders args result edges, interp_width]
  rfl

theorem fixedFunction_unfold_eqtype {scope arity : Nat} (E : ExternalCtx) (L : LocalCtx)
    (env : Vector Lft scope) (binders : Nat) (args : ScopedArguments (scope + binders) arity)
    (result : ScopedType (scope + binders)) (edges : List (LifetimeRef (scope + binders) × LifetimeRef (scope + binders))) :
    eqtype E L (fixedFunction (GF := GF) env binders args result edges)
      ((ScopedType.function binders args result edges).interp env ⟨[], []⟩ (fixedFunction env binders args result edges)) :=
  fixpoint_unfold_eqtype E L _ (function_contractive binders args result edges env ⟨[], []⟩)

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.ScopedType
