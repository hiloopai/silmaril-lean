module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Classify.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Forward.Example.Defs

/-! # A transient row, a two-row silent cycle, and an escape

The signature is #8140's `query : unit + unit → unit + unit`, with two ordered
exits. `cycG` has five `unit` rows:
- **row `0` (visible)**: `r := query(inr ()); case r { _ ⇒ br 1 () } { _ ⇒ br 4 () }`;
- **row `1` (silent, transient)**: `br 2 ()`;
- **rows `2` and `3` (silent, a two-row cycle)**: `br 3 ()` and `br 2 ()`;
- **row `4` (silent, escaping)**: `exit₁ ()`, the second ordered exit.

The classifier finds rows `1, 2, 3` diverging and row `4` terminating.
`cycFinal` is the normalized program: the query, then the canonical spin on
`inl`, or exit `1` on `inr`.
-/

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase.ClassifyExample

open SSA.FiniteSum (append)
open ForwardExample (QOp exitD)

local notation "Un" => (Ty.unit : Ty Unit)
local notation "UU" => (Ty.coprod Ty.unit Ty.unit : Ty Unit)

abbrev cycR : Fin 5 → Ty Unit := fun _ => Un
abbrev finR : Fin 2 → Ty Unit := fun _ => Un
abbrev cycSilent : Fin 5 → Bool := ![false, true, true, true, true]

def cycG : FiniteCFG QOp 5 2 0 :=
  ⟨.br 0 .unit, ![.let₁ (.op .query (.inr .unit)) (.case (.bv 0) (.br 1 .unit) (.br 4 .unit)),
    .br 2 .unit, .br 3 .unit, .br 2 .unit, .br 6 .unit]⟩

def unitJump {m : Nat} {γ : BoundCtx (Ty Unit) m} {rows : Nat} (R : Fin rows → Ty Unit) (t : Fin (rows + 2))
    (h : append R exitD t = Un) : Body QOp (append R exitD) γ (.br t .unit) :=
  Body.br t ⟨.unit, castLD h.symm .unit⟩

def cycW : Witness cycG BoundCtx.nil cycR exitD where
  entry := unitJump cycR 0 rfl
  block j := Fin.cases
    (Body.let₁ (A := UU) ⟨.op QOp.query (.inr .unit), .op (.inr .unit)⟩
      (Body.case (A := Un) (B := Un) ⟨.bv 0, .bv⟩ (unitJump cycR 1 rfl) (unitJump cycR 4 rfl)))
    (fun k => Fin.cases (unitJump cycR 2 rfl) (fun k => Fin.cases (unitJump cycR 3 rfl)
      (fun k => Fin.cases (unitJump cycR 2 rfl) (fun k => Fin.cases (unitJump cycR 6 rfl)
        (fun k => k.elim0) k) k) k) k) j

def fin0 : Flat QOp (2 + 2) 1 :=
  .let₁ (.op .query (.inr .unit)) (.case (.bv 0) (.let₁ .unit (.br 1 .unit)) (.let₁ .unit (.br 3 .unit)))

def cycFinal : FiniteCFG QOp 2 2 0 := ⟨.br 0 .unit, ![fin0, .br 1 .unit]⟩

def finW : Witness cycFinal BoundCtx.nil finR exitD where
  entry := unitJump finR 0 rfl
  block j := Fin.cases
    (Body.let₁ (A := UU) ⟨.op QOp.query (.inr .unit), .op (.inr .unit)⟩
      (Body.case (A := Un) (B := Un) ⟨.bv 0, .bv⟩
        (Body.let₁ (A := Un) ⟨.unit, .unit⟩ (unitJump finR 1 rfl))
        (Body.let₁ (A := Un) ⟨.unit, .unit⟩ (unitJump finR 3 rfl))))
    (fun k => Fin.cases (unitJump finR 1 rfl) (fun k => k.elim0) k) j

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase.ClassifyExample
