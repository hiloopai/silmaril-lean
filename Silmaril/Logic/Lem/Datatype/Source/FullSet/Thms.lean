module

public import Silmaril.Logic.Lem.Datatype.Source.FullSet.Defs
public import Silmaril.Logic.Lem.Sugar.Sets.Defs
import Silmaril.Proofs.Logic.Lem.Datatype.Source.FullSet

/-! # Cantor's obstruction to a full-set recursive constructor -/

public section
namespace Silmaril.Logic.Lem.Datatype.Source.FullSet
open Core

/-- Fix one label. The full powerset contains a distinct layer for
every subset of the recursive carrier, even without induction. -/
theorem noNode {A T : Type*} [Nonempty A] (node : Set (A × T) → T) :
    ¬ Function.Injective node :=
  Proofs.noNode node

/-- The Boolean characteristic functions used by the standard model. -/
theorem noPredicateNode {A T : Type*} [Nonempty A] (node : ((A × T) → Bool) → T) :
    ¬ Function.Injective node :=
  Proofs.noPredicateNode node

/-- Every recognized field rules out an injective constructor at this
instance. Core carriers supply a point for the label type. -/
theorem rejected {n} {D : TypeModel} (full : Sugar.Sets.Realizes D) (δ : TyEnv n) {self field : Ty n}
    (found : (label? self field).isSome) (node : Val δ field → Val δ self) : ¬ Function.Injective node :=
  Proofs.rejected full δ found node

theorem diagnostic_sound {n} {D : TypeModel} (full : Sugar.Sets.Realizes D) (δ : TyEnv n)
    {self field : Ty n} (warn : diagnostic self field = obstruction)
    (node : Val δ field → Val δ self) : ¬ Function.Injective node := by
  unfold diagnostic at warn
  split at warn <;> first | exact rejected full δ (by assumption) node |
    exact ((by decide : unsupported ≠ obstruction) warn).elim

end Silmaril.Logic.Lem.Datatype.Source.FullSet
