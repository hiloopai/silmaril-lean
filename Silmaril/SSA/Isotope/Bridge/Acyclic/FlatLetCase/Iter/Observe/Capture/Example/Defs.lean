module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Capture.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Classify.Example.Defs

/-! # A read-only capture selects the spin or the second ordered exit

The signature is #8140's `query : unit + unit → unit + unit`, fully visible,
with two ordered exits. One read-only capture `κ : unit + unit`.
- `capG`:
  - row `0` is `r := query(inl ()); br 1 ()`;
  - row `1` (silent) is `case κ { br 1 () } { exit₁ () }`. On `inl` it
    spins; on `inr` it leaves through the second ordered exit.

  The routing reads the capture, so row `1` is in forwarding form only after
  specialization and `caseBeta`.
- `capG'`:
  - row `0` is `r := query(inl ()); case κ { exit₁ () } { br 1 () }`;
  - row `1` is the spin `br 1 ()`.

  The capture selects the opposite behavior.

The closed certificates per valuation:
- `spinG`: the request, then the spin;
- `exitG`: the request, then a forwarding row to exit `1`;
- `qExitG`: the request, then exit `1` directly.
-/

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase.CaptureExample

open SSA.FiniteSum (append)
open ForwardExample (QOp exitD)
open ClassifyExample (unitJump)

local notation "Un" => (Ty.unit : Ty Unit)
local notation "UU" => (Ty.coprod Ty.unit Ty.unit : Ty Unit)

/-- One read-only capture of type `unit + unit`. -/
abbrev capβ : BoundCtx (Ty Unit) 1 := (BoundCtx.nil : BoundCtx (Ty Unit) 0).snoc UU

abbrev capR : Fin 2 → Ty Unit := fun _ => Un

def capRow0 : Flat QOp (2 + 2) 2 := .let₁ (.op .query (.inl .unit)) (.br 1 .unit)
def capRow1 : Flat QOp (2 + 2) 2 := .case (.bv 1) (.br 1 .unit) (.br 3 .unit)

def capG : FiniteCFG QOp 2 2 1 := ⟨.br 0 .unit, ![capRow0, capRow1]⟩

def capW : Witness capG capβ capR exitD where
  entry := unitJump capR 0 rfl
  block j := Fin.cases (Body.let₁ (A := UU) ⟨.op QOp.query (.inl .unit), .op (.inl .unit)⟩ (unitJump capR 1 rfl))
    (fun k => Fin.cases (Body.case (A := Un) (B := Un) ⟨.bv 1, .bv⟩ (unitJump capR 1 rfl) (unitJump capR 3 rfl))
      (fun k => k.elim0) k) j

def capRow0' : Flat QOp (2 + 2) 2 :=
  .let₁ (.op .query (.inl .unit)) (.case (.bv 2) (.br 3 .unit) (.br 1 .unit))

def capG' : FiniteCFG QOp 2 2 1 := ⟨.br 0 .unit, ![capRow0', .br 1 .unit]⟩

def capW' : Witness capG' capβ capR exitD where
  entry := unitJump capR 0 rfl
  block j := Fin.cases (Body.let₁ (A := UU) ⟨.op QOp.query (.inl .unit), .op (.inl .unit)⟩
      (Body.case (A := Un) (B := Un) ⟨.bv 2, .bv⟩ (unitJump capR 3 rfl) (unitJump capR 1 rfl)))
    (fun k => Fin.cases (unitJump capR 1 rfl) (fun k => k.elim0) k) j

/-- The request, then a jump to row `1`. -/
def qSpin0 : Flat QOp (2 + 2) 1 := .let₁ (.op .query (.inl .unit)) (.br 1 .unit)

/-- The request, then exit `1`. -/
def qExit0 : Flat QOp (2 + 2) 1 := .let₁ (.op .query (.inl .unit)) (.br 3 .unit)

def qSpin0W : Body QOp (append capR exitD) ((BoundCtx.nil : BoundCtx (Ty Unit) 0).snoc Un) qSpin0 :=
  Body.let₁ (A := UU) ⟨.op QOp.query (.inl .unit), .op (.inl .unit)⟩ (unitJump capR 1 rfl)

def qExit0W : Body QOp (append capR exitD) ((BoundCtx.nil : BoundCtx (Ty Unit) 0).snoc Un) qExit0 :=
  Body.let₁ (A := UU) ⟨.op QOp.query (.inl .unit), .op (.inl .unit)⟩ (unitJump capR 3 rfl)

def spinG : FiniteCFG QOp 2 2 0 := ⟨.br 0 .unit, ![qSpin0, .br 1 .unit]⟩
def exitG : FiniteCFG QOp 2 2 0 := ⟨.br 0 .unit, ![qSpin0, .br 3 .unit]⟩
def qExitG : FiniteCFG QOp 2 2 0 := ⟨.br 0 .unit, ![qExit0, .br 1 .unit]⟩

def spinGW : Witness spinG BoundCtx.nil capR exitD where
  entry := unitJump capR 0 rfl
  block j := Fin.cases qSpin0W (fun k => Fin.cases (unitJump capR 1 rfl) (fun k => k.elim0) k) j

def exitGW : Witness exitG BoundCtx.nil capR exitD where
  entry := unitJump capR 0 rfl
  block j := Fin.cases qSpin0W (fun k => Fin.cases (unitJump capR 3 rfl) (fun k => k.elim0) k) j

def qExitGW : Witness qExitG BoundCtx.nil capR exitD where
  entry := unitJump capR 0 rfl
  block j := Fin.cases qExit0W (fun k => Fin.cases (unitJump capR 1 rfl) (fun k => k.elim0) k) j

abbrev rowSilent : Fin 2 → Bool := ![false, true]

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase.CaptureExample
