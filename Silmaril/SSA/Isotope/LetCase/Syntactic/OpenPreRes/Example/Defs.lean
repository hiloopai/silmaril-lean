module

public import Silmaril.SSA.Isotope.LetCase.Syntactic.OpenPreRes.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreRes.Example.Defs

/-! # A free enumeration name into a sum-with-payload generator

The signature of `PreResExample` (pure `h : Three → (() + unit)`, primitives
`lo ≤ hi : () → unit`) over the free name `x : Three`.
- `ouse l` is `case h(x) of inl a => l(a) | inr _ => ()`;
- `olit l` is the same at the literal `c₁ = inr (inl ())` in place of `x`.
-/

@[expose] public section

namespace Silmaril.Isotope.LetCase.Syntactic.OpenPreResExample

open Silmaril.Isotope.LetCase.LocallyNameless (Derivation Tm)
open Structural.Finite.Stop.PureAtom.PreEnum.ETy
open Structural.Finite.Stop.PureAtom.PreRes (RSig)
open Structural.Finite.Stop.PureAtom.PreResExample (Sig hOp R)
open Structural.Finite.Stop.PureAtom.PreEnumExample (Three T3)
open Structural.Finite.Stop.PureAtom.PreGenExample (Lv N)

/-- The free name `x : Three`. -/
abbrev Γx : Ctx String (Ty Unit) := .snoc .nil (some "x") T3

/-- `case h(x) of inl a => l(a) | inr _ => ()`. -/
abbrev ouse (l : Lv) : Tm String Sig 0 :=
  .case (.op hOp (.fv "x")) (.op (RSig.eprim () l) (.bv 0)) .unit

/-- `case h(c₁) of inl a => l(a) | inr _ => ()`. -/
abbrev olit (l : Lv) : Tm String Sig 0 :=
  .case (.op hOp (.inr (.inl .unit))) (.op (RSig.eprim () l) (.bv 0)) .unit

def dOuse (l : Lv) : Derivation Sig Γx (BoundCtx.nil : BoundCtx (Ty Unit) 0) (ouse l) Ty.unit :=
  .case (.op (f := hOp) (.fv (A := T3) rfl)) (.op (f := (RSig.eprim () l : Sig)) (.bv (ι := 0))) .unit

def dOlit (l : Lv) : Derivation Sig Γx (BoundCtx.nil : BoundCtx (Ty Unit) 0) (olit l) Ty.unit :=
  .case (.op (f := hOp) (.inr (.inl .unit))) (.op (f := (RSig.eprim () l : Sig)) (.bv (ι := 0))) .unit

end Silmaril.Isotope.LetCase.Syntactic.OpenPreResExample
