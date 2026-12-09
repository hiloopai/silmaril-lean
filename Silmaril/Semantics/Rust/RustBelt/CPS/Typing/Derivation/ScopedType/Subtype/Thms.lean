module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.ScopedType.Subtype.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.ScopedType.Substitution.Thms

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.ScopedSubtype

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing

open Iris Lifetime Packed
open OwnedDerivation (LifetimeRef)
open RecursiveBody (Polarity)

theorem LifetimeSubstitution.select_binders_environment {scope sourceBinders targetBinders : Nat}
    (selection : LifetimeSubstitution sourceBinders (scope + targetBinders))
    (env : Vector Lft scope) (chosen : Vector Lft targetBinders) :
    (selection.selectBinders scope targetBinders).environment (env ++ chosen) =
      env ++ selection.environment (env ++ chosen) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.ScopedType.select_binders_environment selection env chosen

namespace ScopedType

variable {GF : BundledGFunctors} [TypeG GF]

/-- Frozen function variance interprets syntactic obligations at each
chosen lifetime vector, including all generated `FP_wf` edges. -/
theorem subtype_interp {L : LocalCtx} {metadata : TypeRequirements} {scope : Nat}
    {env : Vector Lft scope} {required : ExternalCtx} {p : Polarity} {a b : ScopedType scope}
    (sub : Subtype L metadata env required p a b) (E : ExternalCtx)
    (available : required ⊆ E) {x y : PackedType GF} (self : subtype E L x y) :
    subtype E L (a.interp env metadata (p.left x y)) (b.interp env metadata (p.right x y)) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.ScopedType.subtype_interp sub E available self

/-- Frozen T-rec at common captured scope and binder count. -/
theorem fixed_function_subtype (E : ExternalCtx) (L : LocalCtx) {required : ExternalCtx}
    (available : required ⊆ E) {scope binders arity : Nat} {env : Vector Lft scope}
    {args₁ args₂ : ScopedArguments (scope + binders) arity} {result₁ result₂ : ScopedType (scope + binders)}
    {edges₁ edges₂ : List (LifetimeRef (scope + binders) × LifetimeRef (scope + binders))}
    (sub : Subtype L ⟨[], []⟩ env required .positive
      (.function binders args₁ result₁ edges₁) (.function binders args₂ result₂ edges₂)) :
    subtype E L (fixedFunction (GF := GF) env binders args₁ result₁ edges₁)
      (fixedFunction env binders args₂ result₂ edges₂) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.ScopedType.fixed_function_subtype E L available sub

end ScopedType

variable {GF : BundledGFunctors} [TypeG GF]

/-- Scoped specialization preserves the guarded recursive hypothesis
at every selected instantiation. Both captured environments keep their
original meanings, even when their binder counts differ. -/
theorem RecursiveCallable.specialization_interp (E : ExternalCtx) (L : LocalCtx) {required : ExternalCtx}
    (available : required ⊆ E) {arity : Nat} {source target : RecursiveCallable arity}
    (sub : RecursiveCallable.Specializes L required source target) :
    subtype E L (source.interp (GF := GF)) target.interp :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.ScopedType.recursive_callable_specialization_interp E L available sub

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing
