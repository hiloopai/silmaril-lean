module

public import Silmaril.SSA.Isotope.LetCase.Syntactic.OpenReflection.Example.Defs
public import Silmaril.SSA.Isotope.LetCase.Syntactic.OpenReflection.Thms

/-! # Regression: open native reflection with a free name and a binder

Over `x : unit` and a bound `y : unit`:
- `Γx` is name-resolved (`nameResolved_Γx`);
- `let z = x in (z, y)` and `(x, y)` have the same native denotation
  (`denote_lhs_eq_rhs`), from their pure-let beta equation through
  `open_abortEquiv_iff`;
- conversely, that equality of denotations gives back the repaired equivalence
  of the open terms (`abortEquiv_of_denote`), so the completeness half applies to
  this open context;
- the empty-theory order sees them as related both ways (`lhs_le_rhs`).

Name resolution is a real condition: an anonymous slot (`Γanon`) and a name
shadowed at a different type (`Γshadow`) fail it. Shadowing at the same type
(`Γsame`) passes.
-/

public section

namespace Silmaril.Isotope.LetCase.Syntactic.OpenExample

open CategoryTheory
open Silmaril.Isotope.LetCase.LocallyNameless (AbortEquiv Refinement)
open Silmaril.Isotope.LetIter.Semantics.Categorical (envObj)
open Silmaril.Isotope.LetCase.Semantics.Categorical (denote)
open LetIter.Semantics.Categorical.Ordered.SetModel (Coin)

local notation "J" => valueInclusion (τ := Ty Empty) (Φ := Coin) false
local notation "M" => nativeTypeModel (τ := Ty Empty) (Φ := Coin) false

theorem nameResolved_Γx : NameResolved Γx := ⟨rfl, trivial⟩

theorem lhs_abortEquiv_rhs : AbortEquiv false Γx βy lhs rhs (Silmaril.product Silmaril.unit Silmaril.unit) :=
  .equiv (.ax (.structural (.letBeta .fv)) dLhs.toHasType dRhs.toHasType)

theorem denote_lhs_eq_rhs : denote J M dLhs = denote J M dRhs :=
  (open_abortEquiv_iff false nameResolved_Γx dLhs dRhs).2 lhs_abortEquiv_rhs

theorem abortEquiv_of_denote :
    AbortEquiv false Γx βy lhs rhs (Silmaril.product Silmaril.unit Silmaril.unit) :=
  (open_abortEquiv_iff false nameResolved_Γx dLhs dRhs).1 denote_lhs_eq_rhs

theorem lhs_le_rhs :
    (order false (fun _ _ _ _ => False) (envObj M Γx βy).obj
      ⟨Silmaril.product Silmaril.unit Silmaril.unit⟩).le (denote J M dLhs) (denote J M dRhs) :=
  (open_order_iff false nameResolved_Γx dLhs dRhs).2 lhs_abortEquiv_rhs

theorem not_nameResolved_anon : ¬ NameResolved Γanon := fun h => h

theorem not_nameResolved_shadow : ¬ NameResolved Γshadow := fun h => by
  simp [NameResolved, SlotsResolve, Ctx.lookup] at h

theorem nameResolved_same : NameResolved Γsame := by
  simp [NameResolved, SlotsResolve, Ctx.lookup]

end Silmaril.Isotope.LetCase.Syntactic.OpenExample
