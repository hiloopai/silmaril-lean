module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreFam.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreEnum.Example.Defs

/-! # Two pure generators `f g : Three → Three`

The family has two generators with the same type, `f` and `g`, indexed by
`Two = unit + unit`. The effectful primitives are `lo ≤ hi : () → Three`. The
context has a bound atom `x : ()` and a bound `y : Three`.
- `fAt p` and `gAt p` are `f(p)` and `g(p)` at a literal `p`;
- `fg` is `f(g(y))` and `gf` is `g(f(y))`;
- `twiceFG` is `let a = f(g(y)) in let b = f(g(y)) in (a, b)`, and `dupFG` is
  `let a = f(g(y)) in (a, a)`;
- `fgEff l` is `f(g(l(x)))`: the composition applied to an effectful argument.
-/

@[expose] public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreFamExample

open LocallyNameless (Derivation Tm)
open Reply (Γ₀)
open PreEnum (ETy)
open PreEnum.ETy
open PreFam (FSig FamTables)
open PreEnumExample (Three c₀ c₁ c₂ T3)
open PreGenExample (Lv N)

/-- Two generator names. -/
abbrev Two : ETy := .sum .one .one

abbrev jf : Two.Idx := .inl .here
abbrev jg : Two.Idx := .inr .here

/-- `f g : Three → Three`, and primitives `() → Three`. -/
abbrev Sig := FSig Empty (fun e => e.elim) (fun e => e.elim) Unit (fun _ => Lv) (fun _ => N)
  (fun _ => T3) Two (fun _ => Three) (fun _ => Three)

abbrev fOp : Sig := FSig.fam jf
abbrev gOp : Sig := FSig.fam jg

/-- `x : (), y : Three`; `y` is `bv 0`, `x` is `bv 1`. -/
abbrev Δ₂ : BoundCtx (Ty Unit) 2 := (BoundCtx.nil.snoc N).snoc T3

/-- `f(p)` and `g(p)` at a literal. -/
abbrev fAt (p : Three.Idx) : Tm Empty Sig 2 := .op fOp (lit p)
abbrev gAt (p : Three.Idx) : Tm Empty Sig 2 := .op gOp (lit p)

abbrev dFAt (p : Three.Idx) : Derivation Sig Γ₀ Δ₂ (fAt p) T3 :=
  .op (f := fOp) (litDerivation p)
abbrev dGAt (p : Three.Idx) : Derivation Sig Γ₀ Δ₂ (gAt p) T3 :=
  .op (f := gOp) (litDerivation p)

/-- `f(g(y))` and `g(f(y))`. -/
abbrev fg : Tm Empty Sig 2 := .op fOp (.op gOp (.bv 0))
abbrev gf : Tm Empty Sig 2 := .op gOp (.op fOp (.bv 0))

abbrev dFG : Derivation Sig Γ₀ Δ₂ fg T3 := .op (f := fOp) (.op (f := gOp) (.bv (ι := 0)))
abbrev dGF : Derivation Sig Γ₀ Δ₂ gf T3 := .op (f := gOp) (.op (f := fOp) (.bv (ι := 0)))

/-- `let a = f(g(y)) in let b = f(g(y)) in (a, b)`. -/
abbrev twiceFG : Tm Empty Sig 2 :=
  .let₁ (.op fOp (.op gOp (.bv 0))) (.let₁ (.op fOp (.op gOp (.bv 1))) (.pair (.bv 1) (.bv 0)))

abbrev dTwiceFG : Derivation Sig Γ₀ Δ₂ twiceFG (.product T3 T3) :=
  .let₁ (.op (f := fOp) (.op (f := gOp) (.bv (ι := 0))))
    (.let₁ (.op (f := fOp) (.op (f := gOp) (.bv (ι := 1)))) (.pair (.bv (ι := 1)) (.bv (ι := 0))))

/-- `let a = f(g(y)) in (a, a)`. -/
abbrev dupFG : Tm Empty Sig 2 := .let₁ (.op fOp (.op gOp (.bv 0))) (.pair (.bv 0) (.bv 0))

abbrev dDupFG : Derivation Sig Γ₀ Δ₂ dupFG (.product T3 T3) :=
  .let₁ (.op (f := fOp) (.op (f := gOp) (.bv (ι := 0)))) (.pair (.bv (ι := 0)) (.bv (ι := 0)))

/-- `l(x)`. -/
abbrev call (l : Lv) : Tm Empty Sig 2 := .op (FSig.eprim () l) (.bv 1)

abbrev dCallL (l : Lv) : Derivation Sig Γ₀ Δ₂ (call l) T3 :=
  .op (f := (FSig.eprim () l : Sig)) (.bv (ι := 1))

/-- `f(g(l(x)))`. -/
abbrev fgEff (l : Lv) : Tm Empty Sig 2 := .op fOp (.op gOp (call l))

abbrev dFGEff (l : Lv) : Derivation Sig Γ₀ Δ₂ (fgEff l) T3 :=
  .op (f := fOp) (.op (f := gOp) (dCallL l))

/-- `f` is the identity and `g` is constantly `c₁`. -/
def ttSep : FamTables Two (fun _ => Three) (fun _ => Three)
  | .inl _, p => p
  | .inr _, _ => c₁

/-- `f` is constantly `c₀` and `g` is constantly `c₁`. -/
def ttConst : FamTables Two (fun _ => Three) (fun _ => Three)
  | .inl _, _ => c₀
  | .inr _, _ => c₁

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreFamExample
