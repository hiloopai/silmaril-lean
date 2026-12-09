module

public import Silmaril.SSA.Isotope.LetCase.Syntactic.OpenReflection.Defs
public import Silmaril.SSA.Isotope.LetIter.Categorical.Ordered.SetModel.Defs

/-! # An open term with a free name and a binder

In the coin signature, over string names:
- the free context `x : unit` (`Γx`) and the bound context `y : unit` (`βy`);
- `lhs := let z = x in (z, y)` and `rhs := (x, y)`, with their derivations.

Two contexts that are not name-resolved: an anonymous slot, and `x`
shadowed at a different type.
-/

@[expose] public section

namespace Silmaril.Isotope.LetCase.Syntactic.OpenExample

open Silmaril.Isotope.LetCase.LocallyNameless (Tm Derivation)
open LetIter.Semantics.Categorical.Ordered.SetModel (Coin)

/-- `x : unit`. -/
abbrev Γx : Ctx String (Ty Empty) := .snoc .nil (some "x") Silmaril.unit

/-- One bound variable `y : unit`. -/
abbrev βy : BoundCtx (Ty Empty) 1 := .snoc .nil Silmaril.unit

/-- `let z = x in (z, y)`. -/
abbrev lhs : Tm String Coin 1 := .let₁ (.fv "x") (.pair (.bv 0) (.bv 1))

/-- `(x, y)`. -/
abbrev rhs : Tm String Coin 1 := .pair (.fv "x") (.bv 0)

def dLhs : Derivation Coin Γx βy lhs (Silmaril.product Silmaril.unit Silmaril.unit) :=
  .let₁ (.fv (A := Silmaril.unit) rfl) (.pair .bv .bv)

def dRhs : Derivation Coin Γx βy rhs (Silmaril.product Silmaril.unit Silmaril.unit) :=
  .pair (.fv rfl) .bv

/-- An anonymous slot. -/
abbrev Γanon : Ctx String (Ty Empty) := .snoc .nil none Silmaril.unit

/-- `x : unit, x : unit + unit`: the older slot is shadowed at a different type. -/
abbrev Γshadow : Ctx String (Ty Empty) :=
  .snoc (.snoc .nil (some "x") Silmaril.unit) (some "x") (Silmaril.coprod Silmaril.unit Silmaril.unit)

/-- `x : unit, x : unit`: shadowing at the same type. -/
abbrev Γsame : Ctx String (Ty Empty) :=
  .snoc (.snoc .nil (some "x") Silmaril.unit) (some "x") Silmaril.unit

end Silmaril.Isotope.LetCase.Syntactic.OpenExample
