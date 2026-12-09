module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreDisc.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreGen.Example.Defs

/-! # One discriminator beside an ordered primitive

One atom sort `()` and one bound atom `x : ()`. The signature has the pure
discriminator `d : unit → unit + unit` and effectful primitives
`lo ≤ hi : () → unit`. It has no product generators.
- `twice` is `let a = d() in let b = d() in (a, b)`, and `dup` is
  `let a = d() in (a, a)`;
- `dEff l` is `d(l(x))`: the discriminator applied to an effectful argument.
-/

@[expose] public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreDiscExample

open LocallyNameless (Derivation Tm)
open Reply (Γ₀)
open PreProd (PTy)
open PreDisc (DSig dCall)
open PreGenExample (Lv N Δx)

/-- `d`, and primitives `() → unit`. -/
abbrev Sig := DSig Empty (fun e => e.elim) (fun e => e.elim) Unit (fun _ => Lv) (fun _ => N)
  (fun _ => Ty.unit)

/-- `unit + unit`. -/
abbrev B : Ty Unit := .coprod .unit .unit

abbrev dDer {n : Nat} {Δ : BoundCtx (Ty Unit) n} : Derivation Sig Γ₀ Δ dCall B :=
  .op (f := (DSig.disc : Sig)) .unit

/-- `let a = d() in let b = d() in (a, b)`. -/
abbrev twice : Tm Empty Sig 1 := .let₁ dCall (.let₁ dCall (.pair (.bv 1) (.bv 0)))

abbrev dTwice : Derivation Sig Γ₀ Δx twice (.product B B) :=
  .let₁ dDer (.let₁ dDer (.pair (.bv (ι := 1)) (.bv (ι := 0))))

/-- `let a = d() in (a, a)`. -/
abbrev dup : Tm Empty Sig 1 := .let₁ dCall (.pair (.bv 0) (.bv 0))

abbrev dDup : Derivation Sig Γ₀ Δx dup (.product B B) :=
  .let₁ dDer (.pair (.bv (ι := 0)) (.bv (ι := 0)))

/-- The literal `inl ()`. -/
abbrev litL : Tm Empty Sig 1 := .inl .unit

abbrev dLitL : Derivation Sig Γ₀ Δx litL B := .inl .unit

/-- `l(x)`. -/
abbrev call (l : Lv) : Tm Empty Sig 1 := .op (DSig.eprim () l) (.bv 0)

abbrev dCallL (l : Lv) : Derivation Sig Γ₀ Δx (call l) Ty.unit :=
  .op (f := (DSig.eprim () l : Sig)) (.bv (ι := 0))

/-- `d(l(x))`. -/
abbrev dEff (l : Lv) : Tm Empty Sig 1 := .op DSig.disc (call l)

abbrev dDEff (l : Lv) : Derivation Sig Γ₀ Δx (dEff l) B :=
  .op (f := (DSig.disc : Sig)) (dCallL l)

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreDiscExample
