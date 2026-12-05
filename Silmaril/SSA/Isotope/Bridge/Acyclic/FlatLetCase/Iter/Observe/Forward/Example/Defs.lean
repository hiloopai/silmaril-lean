module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Forward.Defs

/-! # A visible reply routed through a silent row

The signature has one request, `query : unit + unit → unit + unit`, whose
operand is observed. There are two ordered exits, both of type `unit`.

`fwdG` has three rows:
- **Row `0` (visible)**: `r := query(inl ()); br 1 r`. The reply goes to
  the silent row.
- **Row `1` (silent)**: `case p { _ ⇒ br 2 (inr ()) } { _ ⇒ exit₁ () }`.
  An `inl` reply goes to the next request with operand `inr ()`. An `inr`
  reply leaves through the second ordered exit.
- **Row `2` (visible)**: `r := query(p); case r { _ ⇒ br 0 () } { _ ⇒ exit₀ () }`.
  It queries with the forwarded operand.

The silent row is reached from a visible row mid-loop, every time around.

`fwdSmall` is the result of eliminating row `1`. Row `0` makes its query,
then cases on the reply directly. Row `2` becomes row `1`.
-/

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase.ForwardExample

open SSA.FiniteSum (append)

local notation "Un" => (Ty.unit : Ty Unit)
local notation "UU" => (Ty.coprod Ty.unit Ty.unit : Ty Unit)

/-- One observed request with a `unit + unit` operand. -/
inductive QOp : Type
  | query

instance : HasTy QOp (Ty Unit) := ⟨fun _ => .coprod .unit .unit, fun _ => .coprod .unit .unit⟩
instance : HasEff QOp Bool := ⟨fun _ => true⟩

abbrev exitD : Fin 2 → Ty Unit := ![Un, Un]
abbrev fwdR : Fin 3 → Ty Unit := ![Un, UU, UU]
abbrev smallR : Fin 2 → Ty Unit := ![Un, UU]

/-- Row `0`, visible: query `inl ()`, forward the reply to row `1`. -/
def row0 : Flat QOp (3 + 2) 1 := .let₁ (.op .query (.inl .unit)) (.br 1 (.bv 0))
/-- Row `1`, silent: route the reply. -/
def row1 : Flat QOp (3 + 2) 1 := .case (.bv 0) (.br 2 (.inr .unit)) (.br 4 .unit)
/-- Row `2`, visible: query the forwarded operand. -/
def row2 : Flat QOp (3 + 2) 1 := .let₁ (.op .query (.bv 0)) (.case (.bv 0) (.br 0 .unit) (.br 3 .unit))

def fwdG : FiniteCFG QOp 3 2 0 := ⟨.br 0 .unit, ![row0, row1, row2]⟩

def fwdW : Witness fwdG BoundCtx.nil fwdR exitD where
  entry := Body.br 0 ⟨.unit, castLD (rfl : append fwdR exitD 0 = Un).symm .unit⟩
  block j := Fin.cases
    (Body.let₁ (A := UU) ⟨.op QOp.query (.inl .unit), .op (.inl .unit)⟩
      (Body.br 1 ⟨.bv 0, castLD (rfl : append fwdR exitD 1 = UU).symm .bv⟩))
    (fun k => Fin.cases
      (Body.case (A := Un) (B := Un) ⟨.bv 0, .bv⟩
        (Body.br 2 ⟨.inr .unit, castLD (rfl : append fwdR exitD 2 = UU).symm (.inr .unit)⟩)
        (Body.br 4 ⟨.unit, castLD (rfl : append fwdR exitD 4 = Un).symm .unit⟩))
      (fun k => Fin.cases
        (Body.let₁ (A := UU) ⟨.op QOp.query (.bv 0), .op .bv⟩
          (Body.case (A := Un) (B := Un) ⟨.bv 0, .bv⟩
            (Body.br 0 ⟨.unit, castLD (rfl : append fwdR exitD 0 = Un).symm .unit⟩)
            (Body.br 3 ⟨.unit, castLD (rfl : append fwdR exitD 3 = Un).symm .unit⟩)))
        (fun k => k.elim0) k) k) j

/-- Row `0` after elimination: query, then route the reply directly. -/
def small0 : Flat QOp (2 + 2) 1 :=
  .let₁ (.op .query (.inl .unit)) (.let₁ (.bv 0) (.case (.bv 0) (.br 1 (.inr .unit)) (.br 3 .unit)))
def small1 : Flat QOp (2 + 2) 1 := .let₁ (.op .query (.bv 0)) (.case (.bv 0) (.br 0 .unit) (.br 2 .unit))

def fwdSmall : FiniteCFG QOp 2 2 0 := ⟨.br 0 .unit, ![small0, small1]⟩

def smallW : Witness fwdSmall BoundCtx.nil smallR exitD where
  entry := Body.br 0 ⟨.unit, castLD (rfl : append smallR exitD 0 = Un).symm .unit⟩
  block j := Fin.cases
    (Body.let₁ (A := UU) ⟨.op QOp.query (.inl .unit), .op (.inl .unit)⟩
      (Body.let₁ (A := UU) ⟨.bv 0, .bv⟩
        (Body.case (A := Un) (B := Un) ⟨.bv 0, .bv⟩
          (Body.br 1 ⟨.inr .unit, castLD (rfl : append smallR exitD 1 = UU).symm (.inr .unit)⟩)
          (Body.br 3 ⟨.unit, castLD (rfl : append smallR exitD 3 = Un).symm .unit⟩))))
    (fun k => Fin.cases
      (Body.let₁ (A := UU) ⟨.op QOp.query (.bv 0), .op .bv⟩
        (Body.case (A := Un) (B := Un) ⟨.bv 0, .bv⟩
          (Body.br 0 ⟨.unit, castLD (rfl : append smallR exitD 0 = Un).symm .unit⟩)
          (Body.br 2 ⟨.unit, castLD (rfl : append smallR exitD 2 = Un).symm .unit⟩)))
      (fun k => k.elim0) k) j

/-- The kept rows: `0 ↦ 0`, `1 ↦ 2`. -/
abbrev keep : Fin 2 → Fin 3 := ![0, 2]

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase.ForwardExample
