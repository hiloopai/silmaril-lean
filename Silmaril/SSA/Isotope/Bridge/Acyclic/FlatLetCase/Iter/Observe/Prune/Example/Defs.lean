module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Prune.Pipeline.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Delete.Example.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Expand.Example.Defs

/-! # State expansion, classification, pruning and the converse

The signature is #8140's `query : unit + unit → unit + unit`, fully visible,
with two ordered exits.
- `escG` (#8152): `r := query(inl ())`, then a state-dependent silent row. On
  `inl` it leaves through exit `1`, the second ordered exit. On `inr` it
  spins.
- `escNorm` (#8152): its state expansion and normalization. Row `1` is
  `exit₁ ()` and row `2` is the spin `br 2 ()`.
- `escNormX`: the same table except that row `2` is `exit₀ ()`, so the `inr`
  reply exits instead of spinning.
- `escP` and `escPX`: the expected pruned classified graphs, two rows and
  one row. `escPW` and `escPXW` are their witnesses, with named entry rows.
-/

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase.PruneExample

open SSA.FiniteSum (append)
open ForwardExample (QOp exitD)
open ClassifyExample (unitJump)
open ExpandExample (escNorm expR exp0 exp0W)

local notation "Un" => (Ty.unit : Ty Unit)
local notation "UU" => (Ty.coprod Ty.unit Ty.unit : Ty Unit)

/-- `escNorm` with the `inr` state row exiting through exit `0`. -/
def escNormX : FiniteCFG QOp 3 2 0 := ⟨.br 0 .unit, ![exp0, .br 4 .unit, .br 3 .unit]⟩

def normXW : Witness escNormX BoundCtx.nil expR exitD where
  entry := unitJump expR 0 rfl
  block j := Fin.cases exp0W (fun k => Fin.cases (unitJump expR 4 rfl)
    (fun k => Fin.cases (unitJump expR 3 rfl) (fun k => k.elim0) k) k) j

abbrev pR : Fin 2 → Ty Unit := fun _ => Un
abbrev pXR : Fin 1 → Ty Unit := fun _ => Un

/-- The pruned entry row of `escNorm`: exit `1` on `inl`, the spin on `inr`. -/
def p0 : Flat QOp (2 + 2) 1 :=
  .let₁ (.op .query (.inl .unit))
    (.let₁ (.bv 0) (.case (.bv 0) (.let₁ (.bv 0) (.br 3 .unit)) (.let₁ (.bv 0) (.br 1 .unit))))

def p0W : Body QOp (append pR exitD) ((BoundCtx.nil : BoundCtx (Ty Unit) 0).snoc Un) p0 :=
  Body.let₁ (A := UU) ⟨.op QOp.query (.inl .unit), .op (.inl .unit)⟩
    (Body.let₁ (A := UU) ⟨.bv 0, .bv⟩ (Body.case (A := Un) (B := Un) ⟨.bv 0, .bv⟩
      (Body.let₁ (A := Un) ⟨.bv 0, .bv⟩ (unitJump pR 3 rfl))
      (Body.let₁ (A := Un) ⟨.bv 0, .bv⟩ (unitJump pR 1 rfl))))

def escP : FiniteCFG QOp 2 2 0 := ⟨.br 0 .unit, ![p0, .br 1 .unit]⟩

def escPW : Witness escP BoundCtx.nil pR exitD where
  entry := unitJump pR 0 rfl
  block j := Fin.cases p0W (fun k => Fin.cases (unitJump pR 1 rfl) (fun k => k.elim0) k) j

/-- The pruned entry row of `escNormX`: exit `1` on `inl`, exit `0` on `inr`. -/
def p0X : Flat QOp (1 + 2) 1 :=
  .let₁ (.op .query (.inl .unit))
    (.let₁ (.bv 0) (.case (.bv 0) (.let₁ (.bv 0) (.br 2 .unit)) (.let₁ (.bv 0) (.br 1 .unit))))

def p0XW : Body QOp (append pXR exitD) ((BoundCtx.nil : BoundCtx (Ty Unit) 0).snoc Un) p0X :=
  Body.let₁ (A := UU) ⟨.op QOp.query (.inl .unit), .op (.inl .unit)⟩
    (Body.let₁ (A := UU) ⟨.bv 0, .bv⟩ (Body.case (A := Un) (B := Un) ⟨.bv 0, .bv⟩
      (Body.let₁ (A := Un) ⟨.bv 0, .bv⟩ (unitJump pXR 2 rfl))
      (Body.let₁ (A := Un) ⟨.bv 0, .bv⟩ (unitJump pXR 1 rfl))))

def escPX : FiniteCFG QOp 1 2 0 := ⟨.br 0 .unit, ![p0X]⟩

def escPXW : Witness escPX BoundCtx.nil pXR exitD where
  entry := unitJump pXR 0 rfl
  block j := Fin.cases p0XW (fun k => k.elim0) j

open LetCase.Structural.Finite.Stop.PureAtom (CVal CEvent) in
/-- The exchange `query(inl ()) ↦ inr ()`. -/
abbrev eR : CEvent Unit QOp :=
  ⟨QOp.query, (Sum.inl PUnit.unit : CVal Unit QOp (instrSrc (τ := Ty Unit) QOp.query)),
    (Sum.inr PUnit.unit : CVal Unit QOp (instrTrg (τ := Ty Unit) QOp.query))⟩

open LetCase.Structural.Finite.Stop.PureAtom (CVal) in
/-- The exit value `exit₀ ()`. -/
abbrev exit0 : CVal Unit QOp (LambdaSSA.Region.packedExitType (List.ofFn exitD)) := Sum.inl PUnit.unit

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase.PruneExample
