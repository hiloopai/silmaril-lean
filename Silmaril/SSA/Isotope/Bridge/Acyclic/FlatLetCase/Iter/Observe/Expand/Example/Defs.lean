module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Expand.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Forward.Example.Defs

/-! # One state escapes, the other spins

The signature is #8140's `query : unit + unit → unit + unit`, with two ordered
exits.

`escG`:
- **row `0` (visible)**: `r := query(inl ()); br 1 r`;
- **row `1` (silent, state `unit + unit`)**: `case p { _ ⇒ exit₁ () } { _ ⇒ br 1 (inr ()) }`.
  State `inl` escapes through the second ordered exit. State `inr` jumps
  back to row `1` in state `inr`, forever.

The pipeline:
1. `escExp` expands row `1` into rows `1 : unit` (state `inl`) and
   `2 : unit` (state `inr`). Row `0` now dispatches the reply.
2. `escNorm` normalizes the specialized blocks to their exact destinations:
   row `1` is `exit₁ ()` and row `2` is the canonical spin `br 2 ()`.
3. `escFinal` eliminates the escaping row (#8140): row `0` queries, then
   exits with `()` on `inl` or enters the spin row on `inr`.
-/

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase.ExpandExample

open SSA.FiniteSum (append)
open ForwardExample (QOp exitD)

local notation "Un" => (Ty.unit : Ty Unit)
local notation "UU" => (Ty.coprod Ty.unit Ty.unit : Ty Unit)

abbrev escR : Fin 2 → Ty Unit := ![Un, UU]
abbrev expR : Fin 3 → Ty Unit := fun _ => Un
abbrev finR : Fin 2 → Ty Unit := fun _ => Un

def escG : FiniteCFG QOp 2 2 0 :=
  ⟨.br 0 .unit, ![.let₁ (.op .query (.inl .unit)) (.br 1 (.bv 0)), .case (.bv 0) (.br 3 .unit) (.br 1 (.inr .unit))]⟩

def escW : Witness escG BoundCtx.nil escR exitD where
  entry := Body.br 0 ⟨.unit, castLD (rfl : append escR exitD 0 = Un).symm .unit⟩
  block j := Fin.cases
    (Body.let₁ (A := UU) ⟨.op QOp.query (.inl .unit), .op (.inl .unit)⟩
      (Body.br 1 ⟨.bv 0, castLD (rfl : append escR exitD 1 = UU).symm .bv⟩))
    (fun k => Fin.cases
      (Body.case (A := Un) (B := Un) ⟨.bv 0, .bv⟩
        (Body.br 3 ⟨.unit, castLD (rfl : append escR exitD 3 = Un).symm .unit⟩)
        (Body.br 1 ⟨.inr .unit, castLD (rfl : append escR exitD 1 = UU).symm (.inr .unit)⟩))
      (fun k => k.elim0) k) j

/-- Dispatch a summand to rows `1` and `2`. -/
def disp12 {m : Nat} : Flat QOp (3 + 2) (m + 1) := .case (.bv 0) (.br 1 (.bv 0)) (.br 2 (.bv 0))

def dispW {m : Nat} {γ : BoundCtx (Ty Unit) m} : Body QOp (append expR exitD) (γ.snoc UU) disp12 :=
  Body.case (A := Un) (B := Un) ⟨.bv 0, .bv⟩ (Body.br 1 ⟨.bv 0, castLD (rfl : append expR exitD 1 = Un).symm .bv⟩)
    (Body.br 2 ⟨.bv 0, castLD (rfl : append expR exitD 2 = Un).symm .bv⟩)

def exp0 : Flat QOp (3 + 2) 1 := .let₁ (.op .query (.inl .unit)) (.let₁ (.bv 0) disp12)
def exp1 : Flat QOp (3 + 2) 1 := .case (.inl (.bv 0)) (.br 4 .unit) (.let₁ (.inr .unit) disp12)
def exp2 : Flat QOp (3 + 2) 1 := .case (.inr (.bv 0)) (.br 4 .unit) (.let₁ (.inr .unit) disp12)

def escExp : FiniteCFG QOp 3 2 0 := ⟨.br 0 .unit, ![exp0, exp1, exp2]⟩

def exp0W : Body QOp (append expR exitD) ((BoundCtx.nil : BoundCtx (Ty Unit) 0).snoc Un) exp0 :=
  Body.let₁ (A := UU) ⟨.op QOp.query (.inl .unit), .op (.inl .unit)⟩ (Body.let₁ (A := UU) ⟨.bv 0, .bv⟩ dispW)

def expTailW (e : LetCase.LocallyNameless.Tm Empty QOp 1)
    (de : LetCase.LocallyNameless.Derivation QOp (Ctx.nil : Ctx Empty (Ty Unit))
      ((BoundCtx.nil : BoundCtx (Ty Unit) 0).snoc Un) e UU) :
    Body QOp (append expR exitD) ((BoundCtx.nil : BoundCtx (Ty Unit) 0).snoc Un)
      (.case e (.br 4 .unit) (.let₁ (.inr .unit) disp12)) :=
  Body.case (A := Un) (B := Un) ⟨e, de⟩ (Body.br 4 ⟨.unit, castLD (rfl : append expR exitD 4 = Un).symm .unit⟩)
    (Body.let₁ (A := UU) ⟨.inr .unit, .inr .unit⟩ dispW)

def expW : Witness escExp BoundCtx.nil expR exitD where
  entry := Body.br 0 ⟨.unit, castLD (rfl : append expR exitD 0 = Un).symm .unit⟩
  block j := Fin.cases exp0W (fun k => Fin.cases (expTailW _ (.inl .bv))
    (fun k => Fin.cases (expTailW _ (.inr .bv)) (fun k => k.elim0) k) k) j

/-- The specialized blocks, normalized to their destinations. -/
def escNorm : FiniteCFG QOp 3 2 0 := ⟨.br 0 .unit, ![exp0, .br 4 .unit, .br 2 .unit]⟩

def normW : Witness escNorm BoundCtx.nil expR exitD where
  entry := Body.br 0 ⟨.unit, castLD (rfl : append expR exitD 0 = Un).symm .unit⟩
  block j := Fin.cases exp0W (fun k => Fin.cases (Body.br 4 ⟨.unit, castLD (rfl : append expR exitD 4 = Un).symm .unit⟩)
    (fun k => Fin.cases (Body.br 2 ⟨.unit, castLD (rfl : append expR exitD 2 = Un).symm .unit⟩)
      (fun k => k.elim0) k) k) j

/-- The classified program: escape on `inl`, canonical spin on `inr`. -/
def fin0 : Flat QOp (2 + 2) 1 :=
  .let₁ (.op .query (.inl .unit)) (.let₁ (.bv 0) (.case (.bv 0) (.let₁ (.bv 0) (.br 3 .unit)) (.br 1 (.bv 0))))

def escFinal : FiniteCFG QOp 2 2 0 := ⟨.br 0 .unit, ![fin0, .br 1 .unit]⟩

def finW : Witness escFinal BoundCtx.nil finR exitD where
  entry := Body.br 0 ⟨.unit, castLD (rfl : append finR exitD 0 = Un).symm .unit⟩
  block j := Fin.cases
    (Body.let₁ (A := UU) ⟨.op QOp.query (.inl .unit), .op (.inl .unit)⟩ (Body.let₁ (A := UU) ⟨.bv 0, .bv⟩
      (Body.case (A := Un) (B := Un) ⟨.bv 0, .bv⟩
        (Body.let₁ (A := Un) ⟨.bv 0, .bv⟩ (Body.br 3 ⟨.unit, castLD (rfl : append finR exitD 3 = Un).symm .unit⟩))
        (Body.br 1 ⟨.bv 0, castLD (rfl : append finR exitD 1 = Un).symm .bv⟩))))
    (fun k => Fin.cases (Body.br 1 ⟨.unit, castLD (rfl : append finR exitD 1 = Un).symm .unit⟩)
      (fun k => k.elim0) k) j

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase.ExpandExample
