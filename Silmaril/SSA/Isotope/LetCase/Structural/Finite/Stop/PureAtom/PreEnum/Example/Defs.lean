module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreEnum.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreGen.Example.Defs

/-! # A pure generator on a three-element enumeration

`Three = unit + (unit + unit)`, with canonical values `c₀ c₁ c₂`. The signature
has the pure generator `d : Three → Three` and effectful primitives
`lo ≤ hi : () → Three`. It has no product generators. The context has a bound
atom `x : ()` and a bound `y : Three`.
- `twice` is `let a = d(y) in let b = d(y) in (a, b)`, and `dup` is
  `let a = d(y) in (a, a)`;
- `dAt p` is `d(p)` at a literal `p`;
- `dEff l` is `d(l(x))`: `d` applied to an effectful argument.
-/

@[expose] public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreEnumExample

open LocallyNameless (Derivation Tm)
open Reply (Γ₀)
open PreEnum (ESig ETy)
open PreEnum.ETy
open PreGenExample (Lv N)

/-- `unit + (unit + unit)`. -/
abbrev Three : ETy := .sum .one (.sum .one .one)

abbrev c₀ : Three.Idx := .inl .here
abbrev c₁ : Three.Idx := .inr (.inl .here)
abbrev c₂ : Three.Idx := .inr (.inr .here)

/-- The type of `Three`. -/
abbrev T3 : Ty Unit := Three.ty

/-- `d : Three → Three`, and primitives `() → Three`. -/
abbrev Sig := ESig Empty (fun e => e.elim) (fun e => e.elim) Unit (fun _ => Lv) (fun _ => N)
  (fun _ => T3) Three Three

/-- `x : (), y : Three`; `y` is `bv 0`, `x` is `bv 1`. -/
abbrev Δ₂ : BoundCtx (Ty Unit) 2 := (BoundCtx.nil.snoc N).snoc T3

/-- `let a = d(y) in let b = d(y) in (a, b)`. -/
abbrev twice : Tm Empty Sig 2 :=
  .let₁ (.op ESig.disc (.bv 0)) (.let₁ (.op ESig.disc (.bv 1)) (.pair (.bv 1) (.bv 0)))

abbrev dTwice : Derivation Sig Γ₀ Δ₂ twice (.product T3 T3) :=
  .let₁ (.op (f := (ESig.disc : Sig)) (.bv (ι := 0)))
    (.let₁ (.op (f := (ESig.disc : Sig)) (.bv (ι := 1))) (.pair (.bv (ι := 1)) (.bv (ι := 0))))

/-- `let a = d(y) in (a, a)`. -/
abbrev dup : Tm Empty Sig 2 := .let₁ (.op ESig.disc (.bv 0)) (.pair (.bv 0) (.bv 0))

abbrev dDup : Derivation Sig Γ₀ Δ₂ dup (.product T3 T3) :=
  .let₁ (.op (f := (ESig.disc : Sig)) (.bv (ι := 0))) (.pair (.bv (ι := 0)) (.bv (ι := 0)))

/-- `d(p)` at a literal. -/
abbrev dAt (p : Three.Idx) : Tm Empty Sig 2 := .op ESig.disc (lit p)

abbrev dDAt (p : Three.Idx) : Derivation Sig Γ₀ Δ₂ (dAt p) T3 :=
  .op (f := (ESig.disc : Sig)) (litDerivation p)

/-- `l(x)`. -/
abbrev call (l : Lv) : Tm Empty Sig 2 := .op (ESig.eprim () l) (.bv 1)

abbrev dCallL (l : Lv) : Derivation Sig Γ₀ Δ₂ (call l) T3 :=
  .op (f := (ESig.eprim () l : Sig)) (.bv (ι := 1))

/-- `d(l(x))`. -/
abbrev dEff (l : Lv) : Tm Empty Sig 2 := .op ESig.disc (call l)

abbrev dDEff (l : Lv) : Derivation Sig Γ₀ Δ₂ (dEff l) T3 :=
  .op (f := (ESig.disc : Sig)) (dCallL l)

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreEnumExample
