module

public import Silmaril.SSA.Isotope.LetCase.Syntactic.OpenPreorder.Defs
public import Silmaril.SSA.Isotope.LetCase.Syntactic.OpenReflection.Example.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.Preorder.Example.Defs

/-! # Open programs over a chain of primitives

Six primitives `unit → unit + unit` with the chain `a ≤ b ≤ c`, an incomparable
`d` and the cycle `e ≤ f ≤ e`, over the free name `x : unit`:
- `lhs := let z = a(x) in case z of inl _ => b(x) | inr _ => c(x)`;
- `rhs := let z = c(x) in case z of inl _ => c(x) | inr _ => c(x)`.
-/

@[expose] public section

namespace Silmaril.Isotope.LetCase.Syntactic.OpenPreorderExample

open Silmaril.Isotope.LetCase.LocallyNameless (Derivation Tm)
open Structural.Finite.Stop.PreorderExample (Lvl Sig prim)
open OpenExample (Γx)

local notation "C2" => Silmaril.coprod (Silmaril.unit : Ty Empty) Silmaril.unit

/-- `let z = a(x) in case z of inl _ => b(x) | inr _ => c(x)`. -/
abbrev lhs : Tm String Sig 0 :=
  .let₁ (.op (prim .a) (.fv "x")) (.case (.bv 0) (.op (prim .b) (.fv "x")) (.op (prim .c) (.fv "x")))

/-- `let z = c(x) in case z of inl _ => c(x) | inr _ => c(x)`. -/
abbrev rhs : Tm String Sig 0 :=
  .let₁ (.op (prim .c) (.fv "x")) (.case (.bv 0) (.op (prim .c) (.fv "x")) (.op (prim .c) (.fv "x")))

def dLhs : Derivation Sig Γx .nil lhs C2 :=
  .let₁ (.op (.fv rfl)) (.case (.bv (ι := 0)) (.op (.fv rfl)) (.op (.fv rfl)))

def dRhs : Derivation Sig Γx .nil rhs C2 :=
  .let₁ (.op (.fv rfl)) (.case (.bv (ι := 0)) (.op (.fv rfl)) (.op (.fv rfl)))

end Silmaril.Isotope.LetCase.Syntactic.OpenPreorderExample
