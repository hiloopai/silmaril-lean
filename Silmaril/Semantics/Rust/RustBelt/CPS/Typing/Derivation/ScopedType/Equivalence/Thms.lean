module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.ScopedType.Equivalence.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.ScopedType.Thms

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.ScopedEquivalence

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.ScopedType

open Iris Lifetime Packed
open OwnedDerivation (LifetimeRef)

variable {GF : BundledGFunctors} [TypeG GF]

/-- Interpret the open callable equivalence while preserving its exact
external contract. Function arguments reverse the self substitutions. -/
theorem equiv_interp (E : ExternalCtx) {L : LocalCtx} {metadata : TypeRequirements} {scope : Nat}
    {env : Vector Lft scope} {required : ExternalCtx} {a b : ScopedType scope}
    (available : required ⊆ E) (same : Equiv L required metadata env a b)
    {x y : PackedType GF} (self : eqtype E L x y) :
    eqtype E L (a.interp env metadata x) (b.interp env metadata y) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.ScopedType.equiv_interp E available same self

/-- Apply the frozen equivalence fixpoint rule to guarded callable heads. -/
theorem fixed_function_equiv (E : ExternalCtx) (L : LocalCtx) {required : ExternalCtx}
    (available : required ⊆ E) {scope binders arity : Nat} {env : Vector Lft scope}
    {args₁ args₂ : ScopedArguments (scope + binders) arity} {result₁ result₂ : ScopedType (scope + binders)}
    {edges₁ edges₂ : List (LifetimeRef (scope + binders) × LifetimeRef (scope + binders))}
    (same : Equiv L required ⟨[], []⟩ env
      (.function binders args₁ result₁ edges₁) (.function binders args₂ result₂ edges₂)) :
    eqtype E L (fixedFunction (GF := GF) env binders args₁ result₁ edges₁)
      (fixedFunction env binders args₂ result₂ edges₂) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.ScopedType.fixed_function_equiv E L available same

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.ScopedType
