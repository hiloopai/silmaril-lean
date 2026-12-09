module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTable.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreGen.Example.Defs

/-! # A Boolean discriminator beside an ordered primitive

One atom sort `()`, a bound atom `x : ()` and a bound Boolean `y : B`
(`B = unit + unit`). The signature has the pure discriminator `d : B → B` and
effectful primitives `lo ≤ hi : () → B`. It has no product generators.
- `twice` is `let a = d(y) in let b = d(y) in (a, b)`, and `dup` is
  `let a = d(y) in (a, a)`;
- `dL` and `dR` are `d(inl ())` and `d(inr ())`;
- `dEff l` is `d(l(x))`: the discriminator applied to an effectful argument.
-/

@[expose] public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTableExample

open LocallyNameless (Derivation Tm)
open Reply (Γ₀)
open PreTable (TSig BTy TabTy dL dR table dispatch)
open PreGenExample (Lv N)

/-- `d : B → B`, and primitives `() → B`. -/
abbrev Sig := TSig Empty (fun e => e.elim) (fun e => e.elim) Unit (fun _ => Lv) (fun _ => N)
  (fun _ => BTy)

/-- `x : (), y : B`; `y` is `bv 0`, `x` is `bv 1`. -/
abbrev Δ₂ : BoundCtx (Ty Unit) 2 := (BoundCtx.nil.snoc N).snoc BTy

/-- `let a = d(y) in let b = d(y) in (a, b)`. -/
abbrev twice : Tm Empty Sig 2 :=
  .let₁ (.op TSig.disc (.bv 0)) (.let₁ (.op TSig.disc (.bv 1)) (.pair (.bv 1) (.bv 0)))

abbrev dTwice : Derivation Sig Γ₀ Δ₂ twice (.product BTy BTy) :=
  .let₁ (.op (f := (TSig.disc : Sig)) (.bv (ι := 0)))
    (.let₁ (.op (f := (TSig.disc : Sig)) (.bv (ι := 1))) (.pair (.bv (ι := 1)) (.bv (ι := 0))))

/-- `let a = d(y) in (a, a)`. -/
abbrev dup : Tm Empty Sig 2 := .let₁ (.op TSig.disc (.bv 0)) (.pair (.bv 0) (.bv 0))

abbrev dDup : Derivation Sig Γ₀ Δ₂ dup (.product BTy BTy) :=
  .let₁ (.op (f := (TSig.disc : Sig)) (.bv (ι := 0))) (.pair (.bv (ι := 0)) (.bv (ι := 0)))

abbrev dDL : Derivation Sig Γ₀ Δ₂ dL BTy := .op (f := (TSig.disc : Sig)) (.inl .unit)

abbrev dDR : Derivation Sig Γ₀ Δ₂ dR BTy := .op (f := (TSig.disc : Sig)) (.inr .unit)

/-- `l(x)`. -/
abbrev call (l : Lv) : Tm Empty Sig 2 := .op (TSig.eprim () l) (.bv 1)

abbrev dCallL (l : Lv) : Derivation Sig Γ₀ Δ₂ (call l) BTy :=
  .op (f := (TSig.eprim () l : Sig)) (.bv (ι := 1))

/-- `d(l(x))`. -/
abbrev dEff (l : Lv) : Tm Empty Sig 2 := .op TSig.disc (call l)

abbrev dDEff (l : Lv) : Derivation Sig Γ₀ Δ₂ (dEff l) BTy :=
  .op (f := (TSig.disc : Sig)) (dCallL l)

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTableExample
