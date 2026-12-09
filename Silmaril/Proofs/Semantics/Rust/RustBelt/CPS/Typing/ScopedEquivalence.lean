module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.ScopedType.Equivalence.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.ScopedType.Thms

import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.RecursiveType.Equivalence.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.PackedType.Recursive.Equivalence.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Function.Subtype.Equivalence.Thms

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.ScopedType

open Silmaril.Semantics.Rust.RustBelt
open CPS.Typing CPS.Typing.ScopedType CPS.Typing.OwnedDerivation
open Iris Lifetime Packed

variable {GF : BundledGFunctors} [TypeG GF]

theorem equiv_interp (E : ExternalCtx) {L : LocalCtx} {metadata : TypeRequirements} {scope : Nat}
    {env : Vector Lft scope} {required : ExternalCtx} {a b : ScopedType scope}
    (available : required ⊆ E) (same : ScopedType.Equiv L required metadata env a b)
    {x y : PackedType GF} (self : eqtype E L x y) :
    eqtype E L (a.interp env metadata x) (b.interp env metadata y) := by
  refine ScopedType.Equiv.rec
    (motive_1 := fun env a b _ => ∀ x y : PackedType GF, eqtype E L x y →
      eqtype E L (a.interp env metadata x) (b.interp env metadata y))
    (motive_2 := fun env a b _ => ∀ x y : PackedType GF, eqtype E L x y →
      List.Forall₂ (eqtype E L) (a.interp env metadata x).toList (b.interp env metadata y).toList)
    ?_ ?_ ?_ ?_ same x y self
  · intro _ _ _ _ same x y self
    exact RecursiveBody.equiv_interp E L available same self
  · intro _ _ _ _ _ _ _ _ _ _ external _ _ argSound resultSound x y self
    rw [ScopedType.interp, ScopedType.interp]
    exact fn_eqtype E L _ _ (fun selected => argSound selected y x ⟨self.2, self.1⟩)
      (fun selected => resultSound selected x y self) external
  · intro _ _
    exact fun _ _ _ => .nil
  · intro _ _ _ _ _ _ _ _ _ earlier last x y self
    simp only [ScopedArguments.interp, Vector.toList_push]
    exact (earlier x y self).append (.cons (last x y self) .nil)

theorem fixed_function_equiv (E : ExternalCtx) (L : LocalCtx) {required : ExternalCtx}
    (available : required ⊆ E) {scope binders arity : Nat} {env : Vector Lft scope}
    {args₁ args₂ : ScopedArguments (scope + binders) arity} {result₁ result₂ : ScopedType (scope + binders)}
    {edges₁ edges₂ : List (LifetimeRef (scope + binders) × LifetimeRef (scope + binders))}
    (same : ScopedType.Equiv L required ⟨[], []⟩ env
      (.function binders args₁ result₁ edges₁) (.function binders args₂ result₂ edges₂)) :
    eqtype E L (fixedFunction (GF := GF) env binders args₁ result₁ edges₁)
      (fixedFunction env binders args₂ result₂ edges₂) :=
  fixpoint_proper E L _ _ (function_contractive binders args₁ result₁ edges₁ env ⟨[], []⟩)
    (function_contractive binders args₂ result₂ edges₂ env ⟨[], []⟩)
    (fun _ _ self => equiv_interp E available same self)

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.ScopedType
