module

public import Silmaril.SSA.Isotope.LetCase.Syntactic.OpenTheory.Defs
public import Silmaril.SSA.Isotope.LetCase.Syntactic.OpenReflection.Example.Defs
public import Silmaril.SSA.Isotope.LetCase.Syntactic.Example.Defs

/-! # Open coin terms for primitive-theory transport

Over `x : unit` and a bound `y : unit` (`Γx`, `βy`):
- `let z = x in inl ()` and `let z = x in flip ()`, for the closed coin theory
  `caseFlip` read under a binder;
- the open theory `openFlip`, whose single instance `inl x ⊑ flip x` mentions
  the free name `x`, with its two sides.
-/

@[expose] public section

namespace Silmaril.Isotope.LetCase.Syntactic.OpenTheoryExample

open Silmaril.Isotope.LetCase.LocallyNameless (Tm Derivation TypedRelation)
open LetIter.Semantics.Categorical.Ordered.SetModel (Coin)
open OpenExample (Γx βy)

local notation "C2" => Silmaril.coprod (Silmaril.unit : Ty Empty) Silmaril.unit

/-- `let z = x in inl ()`. -/
def dInl : Derivation Coin Γx βy (.let₁ (.fv "x") (.inl .unit)) C2 :=
  .let₁ (.fv (A := Silmaril.unit) rfl) (.inl .unit)

/-- `let z = x in flip ()`. -/
def dFlip : Derivation Coin Γx βy (.let₁ (.fv "x") (.op .flip .unit)) C2 :=
  .let₁ (.fv (A := Silmaril.unit) rfl) (.op .unit)

/-- An open theory with the single instance `inl x ⊑ flip x`. -/
def openFlip : TypedRelation String Coin (Ty Empty) :=
  fun _ a b A => a = .inl (.fv "x") ∧ b = .op .flip (.fv "x") ∧ A = C2

/-- `inl x`. -/
def dInlX : Derivation Coin Γx βy (.inl (.fv "x")) C2 := .inl (.fv rfl)

/-- `flip x`. -/
def dFlipX : Derivation Coin Γx βy (.op .flip (.fv "x")) C2 := .op (.fv rfl)

end Silmaril.Isotope.LetCase.Syntactic.OpenTheoryExample
