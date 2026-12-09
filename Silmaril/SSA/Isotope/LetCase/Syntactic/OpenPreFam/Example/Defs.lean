module

public import Silmaril.SSA.Isotope.LetCase.Syntactic.OpenPreFam.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreFam.Example.Defs

/-! # A free enumeration name through two pure generators

The signature of `PreFamExample` (pure `f g : Three → Three`, primitives
`lo ≤ hi : () → Three`) over the free name `x : Three`.
- `gThenF` is `let a = g(x) in f(a)`: `x` goes through `g`, then, below the
  binder, through `f`;
- `fThenG` is `let a = f(x) in g(a)`, the other order;
- `fgx` is `f(g(x))`.
-/

@[expose] public section

namespace Silmaril.Isotope.LetCase.Syntactic.OpenPreFamExample

open Silmaril.Isotope.LetCase.LocallyNameless (Derivation Tm)
open Structural.Finite.Stop.PureAtom.PreFamExample (Sig fOp gOp)
open Structural.Finite.Stop.PureAtom.PreEnumExample (T3)

/-- The free name `x : Three`. -/
abbrev Γx : Ctx String (Ty Unit) := .snoc .nil (some "x") T3

/-- `let a = g(x) in f(a)`. -/
abbrev gThenF : Tm String Sig 0 := .let₁ (.op gOp (.fv "x")) (.op fOp (.bv 0))

/-- `let a = f(x) in g(a)`. -/
abbrev fThenG : Tm String Sig 0 := .let₁ (.op fOp (.fv "x")) (.op gOp (.bv 0))

/-- `f(g(x))`. -/
abbrev fgx : Tm String Sig 0 := .op fOp (.op gOp (.fv "x"))

def dGThenF : Derivation Sig Γx (BoundCtx.nil : BoundCtx (Ty Unit) 0) gThenF T3 :=
  .let₁ (.op (f := gOp) (.fv (A := T3) rfl)) (.op (f := fOp) (.bv (ι := 0)))

def dFThenG : Derivation Sig Γx (BoundCtx.nil : BoundCtx (Ty Unit) 0) fThenG T3 :=
  .let₁ (.op (f := fOp) (.fv (A := T3) rfl)) (.op (f := gOp) (.bv (ι := 0)))

def dFgx : Derivation Sig Γx (BoundCtx.nil : BoundCtx (Ty Unit) 0) fgx T3 :=
  .op (f := fOp) (.op (f := gOp) (.fv (A := T3) rfl))

end Silmaril.Isotope.LetCase.Syntactic.OpenPreFamExample
