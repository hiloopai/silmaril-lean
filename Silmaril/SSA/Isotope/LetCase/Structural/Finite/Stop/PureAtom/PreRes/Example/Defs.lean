module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreRes.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreEnum.Example.Defs

/-! # A pure generator returning a sum with an atom payload

One generator `h : Three → (() + unit)`. Its result is a sum whose left
injection carries an atom of sort `()`. The effectful primitives are
`lo ≤ hi : () → unit`.

`use l p` is `case h(p) of inl a => l(a) | inr _ => ()`: the payload returned by
the pure generator feeds the effectful operand of `l`.
-/

@[expose] public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreResExample

open LocallyNameless (Derivation Tm)
open Reply (Γ₀)
open PreEnum (ETy)
open PreEnum.ETy
open PreRes (RSig ResTables)
open PreEnumExample (Three c₀ c₁ c₂ T3)
open PreGenExample (Lv N)

/-- One generator name. -/
abbrev One : ETy := .one

abbrev jh : One.Idx := .here

/-- `() + unit`: a tag with an atom payload on the left. -/
abbrev R : Ty Unit := .coprod N .unit

/-- `h : Three → () + unit`, and primitives `() → unit`. -/
abbrev Sig := RSig Empty (fun e => e.elim) (fun e => e.elim) Unit (fun _ => Lv) (fun _ => N)
  (fun _ => Ty.unit) One (fun _ => Three) (fun _ => R)

abbrev hOp : Sig := RSig.fam jh

/-- `case h(p) of inl a => l(a) | inr _ => ()`. -/
abbrev use (l : Lv) (p : Three.Idx) : Tm Empty Sig 0 :=
  .case (.op hOp (lit p)) (.op (RSig.eprim () l) (.bv 0)) .unit

abbrev dUse (l : Lv) (p : Three.Idx) :
    Derivation Sig Γ₀ (BoundCtx.nil : BoundCtx (Ty Unit) 0) (use l p) Ty.unit :=
  .case (.op (f := hOp) (litDerivation p)) (.op (f := (RSig.eprim () l : Sig)) (.bv (ι := 0))) .unit

/-- A number for each value of `Three`. -/
def idx : Three.Idx → Nat
  | .inl _ => 0
  | .inr (.inl _) => 1
  | .inr (.inr _) => 2

/-- **Payload table**: every input is tagged `inl`, with a distinct atom payload. -/
def ttPay : ResTables Unit Sig One (fun _ => Three) (fun _ => R) :=
  fun _ q => Sum.inl (Code.input (idx q))

/-- **Tag table**: `c₀` is tagged `inl` with payload `input 0`; the others are `inr ()`. -/
def ttTag : ResTables Unit Sig One (fun _ => Three) (fun _ => R)
  | _, .inl _ => Sum.inl (Code.input 0)
  | _, .inr _ => Sum.inr PUnit.unit

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreResExample
