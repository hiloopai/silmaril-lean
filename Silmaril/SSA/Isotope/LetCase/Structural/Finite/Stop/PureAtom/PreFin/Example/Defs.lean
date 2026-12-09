module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreFin.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreGen.Example.Defs

/-! # Pure generators with a product input

Two generators, both returning `() + unit`, a sum whose left injection carries
an atom of sort `()`:
- `h : (unit + unit) × (unit + unit) → () + unit`, a product of two bits;
- `g : unit × (unit + unit) → () + unit`, a product with a unit factor.

The effectful primitives are `lo ≤ hi : () → unit`.

- `use l p` is `case h(p) of inl a => l(a) | inr _ => ()`: the payload returned
  by the pure generator at the pair `p` feeds the effectful operand of `l`;
- `arg l b` is `(l(x), b) : unit × (unit + unit)`, an effectful argument of `g`
  whose unit factor is the effectful call.
-/

@[expose] public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreFinExample

open LocallyNameless (Derivation Tm)
open Reply (Γ₀)
open PreEnum (ETy)
open PreFin (FTy FinSig FinTables)
open PreFin.FTy (lit litDerivation)
open PreGenExample (Lv N)

/-- `unit + unit`. -/
abbrev Bit : FTy := .sum .one .one

abbrev b₀ : Bit.Idx := .inl .here
abbrev b₁ : Bit.Idx := .inr .here

/-- `(unit + unit) × (unit + unit)`. -/
abbrev Pair2 : FTy := .prod Bit Bit

/-- `unit × (unit + unit)`. -/
abbrev UBit : FTy := .prod .one Bit

/-- Two generator names. -/
abbrev Two : ETy := .sum .one .one

abbrev jh : Two.Idx := .inl .here
abbrev jg : Two.Idx := .inr .here

/-- The generator inputs. -/
abbrev din : Two.Idx → FTy
  | .inl _ => Pair2
  | .inr _ => UBit

/-- `() + unit`: a tag with an atom payload on the left. -/
abbrev R : Ty Unit := .coprod N .unit

/-- `h : Pair2 → () + unit`, `g : UBit → () + unit`, and primitives `() → unit`. -/
abbrev Sig := FinSig Empty (fun e => e.elim) (fun e => e.elim) Unit (fun _ => Lv) (fun _ => N)
  (fun _ => Ty.unit) Two din (fun _ => R)

abbrev hOp : Sig := FinSig.fam jh
abbrev gOp : Sig := FinSig.fam jg

/-- The pair `(a, b)`. -/
abbrev pr (a b : Bit.Idx) : Pair2.Idx := .pair a b

/-- `case h(p) of inl a => l(a) | inr _ => ()`. -/
abbrev use (l : Lv) (p : Pair2.Idx) : Tm Empty Sig 0 :=
  .case (.op hOp (lit p)) (.op (FinSig.eprim () l) (.bv 0)) .unit

abbrev dUse (l : Lv) (p : Pair2.Idx) :
    Derivation Sig Γ₀ (BoundCtx.nil : BoundCtx (Ty Unit) 0) (use l p) Ty.unit :=
  .case (.op (f := hOp) (litDerivation p)) (.op (f := (FinSig.eprim () l : Sig)) (.bv (ι := 0)))
    .unit

/-- The context `x : ()`. -/
abbrev Δx : BoundCtx (Ty Unit) 1 := BoundCtx.nil.snoc N

/-- `(l(x), b)`: an effectful argument whose unit factor is the call `l(x)`. -/
abbrev arg (l : Lv) (b : Bit.Idx) : Tm Empty Sig 1 :=
  .pair (.op (FinSig.eprim () l) (.bv 0)) (lit b)

abbrev dArg (l : Lv) (b : Bit.Idx) : Derivation Sig Γ₀ Δx (arg l b) (UBit.ty (α := Unit)) :=
  .pair (.op (f := (FinSig.eprim () l : Sig)) (.bv (ι := 0))) (litDerivation b)

/-- `g((l(x), b))`. -/
abbrev callG (l : Lv) (b : Bit.Idx) : Tm Empty Sig 1 := .op gOp (arg l b)

abbrev dCallG (l : Lv) (b : Bit.Idx) : Derivation Sig Γ₀ Δx (callG l b) R :=
  .op (f := gOp) (dArg l b)

/-- A number for each pair of bits. -/
def bit : Bit.Idx → Nat
  | .inl _ => 0
  | .inr _ => 1

def idx : Pair2.Idx → Nat
  | .pair a b => 2 * bit a + bit b

/-- A payload code for each generator input. -/
def payOf : (j : Two.Idx) → (din j).Idx → Nat
  | .inl .here, p => idx p
  | .inr .here, _ => 0

/-- **Payload table**: every input is tagged `inl`; the four pairs of `h` carry
four distinct atom payloads. -/
def ttPay : FinTables Unit Sig Two din (fun _ => R) :=
  fun j q => Sum.inl (Code.input (payOf j q))

/-- A tag for each input: only `h(b₀, b₀)` is tagged `inl`. -/
def tagH : Pair2.Idx → CVal Unit Sig R
  | .pair (.inl _) (.inl _) => Sum.inl (Code.input 0)
  | _ => Sum.inr PUnit.unit

def tagOf : (j : Two.Idx) → (din j).Idx → CVal Unit Sig R
  | .inl .here, p => tagH p
  | .inr .here, _ => Sum.inr PUnit.unit

/-- **Tag table**: `h(b₀, b₀)` is tagged `inl` with payload `input 0`; every other
input is `inr ()`. -/
def ttTag : FinTables Unit Sig Two din (fun _ => R) := tagOf

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreFinExample
