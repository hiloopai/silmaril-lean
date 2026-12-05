module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Collapse.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Forward.Example.Defs

/-! # Closed silent components after a visible request

The signature is #8140's `query : unit + unit → unit + unit`, with two ordered
exits of type `unit`.

**A singleton with a state-varying self-jump** (`oneG`):
- row `0` (visible): `r := query(inl ()); case r { _ ⇒ br 1 (inr ()) } { _ ⇒ exit₁ () }`;
- row `1` (silent): `case p { _ ⇒ br 1 (inr ()) } { _ ⇒ br 1 (inl ()) }`. It
  flips its state forever.

**A two-row cycle** (`twoG`):
- row `0` (visible): `r := query(inr ()); case r { _ ⇒ br 1 (inl ()) } { _ ⇒ exit₁ () }`;
- row `1` (silent): `br 2 p`;
- row `2` (silent): `case p { _ ⇒ br 1 (inr ()) } { _ ⇒ br 1 (inl ()) }`.

In each graph the silent rows form a closed component: operation-free, and
no exit is reachable from them. Collapsing it gives a two-row graph, the
visible row and the canonical `spin` row `br 1 ()`. The visible request
keeps its operand, the `inr` reply keeps its exit, and the `inl` reply now
evaluates its operand and continues at `spin`.
-/

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase.CollapseExample

open SSA.FiniteSum (append)
open ForwardExample (QOp exitD)

local notation "Un" => (Ty.unit : Ty Unit)
local notation "UU" => (Ty.coprod Ty.unit Ty.unit : Ty Unit)

/-- The collapsed shape: the visible row, then `spin`. -/
abbrev spinR : Fin 2 → Ty Unit := ![Un, Un]

def spinW' {g : FiniteCFG QOp 2 2 0} (h0 : Body QOp (append spinR exitD) ((BoundCtx.nil : BoundCtx (Ty Unit) 0).snoc Un)
    (g.block 0)) (h1 : g.block 1 = .br 1 .unit) (he : g.entry = .br 0 .unit) : Witness g BoundCtx.nil spinR exitD where
  entry := he ▸ Body.br 0 ⟨.unit, castLD (rfl : append spinR exitD 0 = Un).symm .unit⟩
  block j := Fin.cases h0 (fun k => Fin.cases (h1 ▸ Body.br 1 ⟨.unit, castLD (rfl : append spinR exitD 1 = Un).symm .unit⟩)
    (fun k => k.elim0) k) j

/-! ## The singleton -/

abbrev oneR : Fin 2 → Ty Unit := ![Un, UU]

def one0 : Flat QOp (2 + 2) 1 := .let₁ (.op .query (.inl .unit)) (.case (.bv 0) (.br 1 (.inr .unit)) (.br 3 .unit))
def flip : Flat QOp (2 + 2) 1 := .case (.bv 0) (.br 1 (.inr .unit)) (.br 1 (.inl .unit))

def oneG : FiniteCFG QOp 2 2 0 := ⟨.br 0 .unit, ![one0, flip]⟩

def oneW : Witness oneG BoundCtx.nil oneR exitD where
  entry := Body.br 0 ⟨.unit, castLD (rfl : append oneR exitD 0 = Un).symm .unit⟩
  block j := Fin.cases
    (Body.let₁ (A := UU) ⟨.op QOp.query (.inl .unit), .op (.inl .unit)⟩
      (Body.case (A := Un) (B := Un) ⟨.bv 0, .bv⟩
        (Body.br 1 ⟨.inr .unit, castLD (rfl : append oneR exitD 1 = UU).symm (.inr .unit)⟩)
        (Body.br 3 ⟨.unit, castLD (rfl : append oneR exitD 3 = Un).symm .unit⟩)))
    (fun k => Fin.cases
      (Body.case (A := Un) (B := Un) ⟨.bv 0, .bv⟩
        (Body.br 1 ⟨.inr .unit, castLD (rfl : append oneR exitD 1 = UU).symm (.inr .unit)⟩)
        (Body.br 1 ⟨.inl .unit, castLD (rfl : append oneR exitD 1 = UU).symm (.inl .unit)⟩))
      (fun k => k.elim0) k) j

/-- The singleton, collapsed. -/
def oneSmall0 : Flat QOp (2 + 2) 1 :=
  .let₁ (.op .query (.inl .unit)) (.case (.bv 0) (.let₁ (.inr .unit) (.br 1 .unit)) (.br 3 .unit))

def oneSmall : FiniteCFG QOp 2 2 0 := ⟨.br 0 .unit, ![oneSmall0, .br 1 .unit]⟩

def oneSmallW : Witness oneSmall BoundCtx.nil spinR exitD :=
  spinW' (Body.let₁ (A := UU) ⟨.op QOp.query (.inl .unit), .op (.inl .unit)⟩
    (Body.case (A := Un) (B := Un) ⟨.bv 0, .bv⟩
      (Body.let₁ (A := UU) ⟨.inr .unit, .inr .unit⟩
        (Body.br 1 ⟨.unit, castLD (rfl : append spinR exitD 1 = Un).symm .unit⟩))
      (Body.br 3 ⟨.unit, castLD (rfl : append spinR exitD 3 = Un).symm .unit⟩))) rfl rfl

abbrev oneC : Fin 2 → Bool := ![false, true]
abbrev oneτ : Fin 2 → Fin 2 := ![0, 1]

/-! ## The two-row cycle -/

abbrev twoR : Fin 3 → Ty Unit := ![Un, UU, UU]

def two0 : Flat QOp (3 + 2) 1 := .let₁ (.op .query (.inr .unit)) (.case (.bv 0) (.br 1 (.inl .unit)) (.br 4 .unit))
def pass : Flat QOp (3 + 2) 1 := .br 2 (.bv 0)
def back : Flat QOp (3 + 2) 1 := .case (.bv 0) (.br 1 (.inr .unit)) (.br 1 (.inl .unit))

def twoG : FiniteCFG QOp 3 2 0 := ⟨.br 0 .unit, ![two0, pass, back]⟩

def twoW : Witness twoG BoundCtx.nil twoR exitD where
  entry := Body.br 0 ⟨.unit, castLD (rfl : append twoR exitD 0 = Un).symm .unit⟩
  block j := Fin.cases
    (Body.let₁ (A := UU) ⟨.op QOp.query (.inr .unit), .op (.inr .unit)⟩
      (Body.case (A := Un) (B := Un) ⟨.bv 0, .bv⟩
        (Body.br 1 ⟨.inl .unit, castLD (rfl : append twoR exitD 1 = UU).symm (.inl .unit)⟩)
        (Body.br 4 ⟨.unit, castLD (rfl : append twoR exitD 4 = Un).symm .unit⟩)))
    (fun k => Fin.cases
      (Body.br 2 ⟨.bv 0, castLD (rfl : append twoR exitD 2 = UU).symm .bv⟩)
      (fun k => Fin.cases
        (Body.case (A := Un) (B := Un) ⟨.bv 0, .bv⟩
          (Body.br 1 ⟨.inr .unit, castLD (rfl : append twoR exitD 1 = UU).symm (.inr .unit)⟩)
          (Body.br 1 ⟨.inl .unit, castLD (rfl : append twoR exitD 1 = UU).symm (.inl .unit)⟩))
        (fun k => k.elim0) k) k) j

/-- The two-row cycle, collapsed. -/
def twoSmall0 : Flat QOp (2 + 2) 1 :=
  .let₁ (.op .query (.inr .unit)) (.case (.bv 0) (.let₁ (.inl .unit) (.br 1 .unit)) (.br 3 .unit))

def twoSmall : FiniteCFG QOp 2 2 0 := ⟨.br 0 .unit, ![twoSmall0, .br 1 .unit]⟩

def twoSmallW : Witness twoSmall BoundCtx.nil spinR exitD :=
  spinW' (Body.let₁ (A := UU) ⟨.op QOp.query (.inr .unit), .op (.inr .unit)⟩
    (Body.case (A := Un) (B := Un) ⟨.bv 0, .bv⟩
      (Body.let₁ (A := UU) ⟨.inl .unit, .inl .unit⟩
        (Body.br 1 ⟨.unit, castLD (rfl : append spinR exitD 1 = Un).symm .unit⟩))
      (Body.br 3 ⟨.unit, castLD (rfl : append spinR exitD 3 = Un).symm .unit⟩))) rfl rfl

abbrev twoC : Fin 3 → Bool := ![false, true, true]
abbrev twoτ : Fin 3 → Fin 2 := ![0, 1, 1]

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase.CollapseExample
