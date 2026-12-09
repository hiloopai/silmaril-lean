module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Spin.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Classify.Example.Defs

/-! # Branch-to-spin regressions

The signature is #8140's `query : unit + unit → unit + unit`, fully visible,
with two ordered exits.
- `cycFinal` (#8156's classified program): `r := query(inr ())`, then the
  canonical spin row `1` on `inl`, or exit `1` on `inr`.
- `opL`: the same program with the request operand `inl ()`.
- `spinNow`: the entry jumps straight to a canonical spin row.
-/

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase.SpinExample

open SSA.FiniteSum (append)
open ForwardExample (QOp exitD)
open ClassifyExample (unitJump finR cycFinal fin0)

local notation "Un" => (Ty.unit : Ty Unit)
local notation "UU" => (Ty.coprod Ty.unit Ty.unit : Ty Unit)

/-- `cycFinal`'s visible row with the operand `inl ()`. -/
def opL0 : Flat QOp (2 + 2) 1 :=
  .let₁ (.op .query (.inl .unit)) (.case (.bv 0) (.let₁ .unit (.br 1 .unit)) (.let₁ .unit (.br 3 .unit)))

def opL : FiniteCFG QOp 2 2 0 := ⟨.br 0 .unit, ![opL0, .br 1 .unit]⟩

/-- The typed visible row, for either operand. -/
def row0W (x : LetCase.LocallyNameless.Tm Empty QOp 1)
    (dx : LetCase.LocallyNameless.Derivation QOp (Ctx.nil : Ctx Empty (Ty Unit))
      ((BoundCtx.nil : BoundCtx (Ty Unit) 0).snoc Un) x UU) :
    Body QOp (append finR exitD) ((BoundCtx.nil : BoundCtx (Ty Unit) 0).snoc Un)
      (.let₁ (.op .query x) (.case (.bv 0) (.let₁ .unit (.br 1 .unit)) (.let₁ .unit (.br 3 .unit)))) :=
  Body.let₁ (A := UU) ⟨.op QOp.query x, .op dx⟩
    (Body.case (A := Un) (B := Un) ⟨.bv 0, .bv⟩
      (Body.let₁ (A := Un) ⟨.unit, .unit⟩ (unitJump finR 1 rfl))
      (Body.let₁ (A := Un) ⟨.unit, .unit⟩ (unitJump finR 3 rfl)))

/-- A witness of `cycFinal` with a named visible row. -/
def cycW' : Witness cycFinal BoundCtx.nil finR exitD where
  entry := unitJump finR 0 rfl
  block j := Fin.cases (row0W (.inr .unit) (.inr .unit)) (fun k => Fin.cases (unitJump finR 1 rfl) (fun k => k.elim0) k) j

def opLW : Witness opL BoundCtx.nil finR exitD where
  entry := unitJump finR 0 rfl
  block j := Fin.cases (row0W (.inl .unit) (.inl .unit)) (fun k => Fin.cases (unitJump finR 1 rfl) (fun k => k.elim0) k) j

abbrev spinR : Fin 1 → Ty Unit := fun _ => Un

/-- The entry enters a canonical spin row at once. -/
def spinNow : FiniteCFG QOp 1 2 0 := ⟨.br 0 .unit, ![.br 0 .unit]⟩

def spinW : Witness spinNow BoundCtx.nil spinR exitD where
  entry := unitJump spinR 0 rfl
  block j := Fin.cases (unitJump spinR 0 rfl) (fun k => k.elim0) j

abbrev rowSilent : Fin 2 → Bool := ![false, true]

open LetCase.Structural.Finite.Stop.PureAtom (CVal) in
/-- The query argument `inr ()`. -/
abbrev argR : CVal Unit QOp (instrSrc (τ := Ty Unit) QOp.query) := Sum.inr PUnit.unit

open LetCase.Structural.Finite.Stop.PureAtom (CVal) in
/-- The query argument `inl ()`. -/
abbrev argL : CVal Unit QOp (instrSrc (τ := Ty Unit) QOp.query) := Sum.inl PUnit.unit

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase.SpinExample
