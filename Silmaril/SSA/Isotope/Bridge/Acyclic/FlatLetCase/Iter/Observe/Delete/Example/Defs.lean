module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Delete.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Classify.Example.Defs

/-! # A two-row terminating chain beside a spin

The signature is #8140's `query : unit + unit → unit + unit`, with two ordered
exits. `chainG` has five `unit` rows:
- **row `0` (visible)**: `r := query(inr ()); case r { _ ⇒ br 1 () } { _ ⇒ br 4 () }`;
- **row `1` (silent, rank 2)**: `br 2 ()`;
- **row `2` (silent, rank 1)**: `exit₁ ()`, the second ordered exit;
- **row `3` (silent)**: `br 3 ()`, a spin;
- **row `4` (visible)**: `s := query(inl ()); case s { _ ⇒ br 2 () } { _ ⇒ br 3 () }`.

Row `2` is entered both from the silent row `1` and directly from the
visible row `4`. Farthest first, row `1` is deleted before row `2`.
-/

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase.DeleteExample

open SSA.FiniteSum (append)
open ForwardExample (QOp exitD)
open ClassifyExample (unitJump)

local notation "Un" => (Ty.unit : Ty Unit)
local notation "UU" => (Ty.coprod Ty.unit Ty.unit : Ty Unit)

abbrev chainR : Fin 5 → Ty Unit := fun _ => Un
abbrev chainSilent : Fin 5 → Bool := ![false, true, true, true, false]

def chainG : FiniteCFG QOp 5 2 0 :=
  ⟨.br 0 .unit, ![.let₁ (.op .query (.inr .unit)) (.case (.bv 0) (.br 1 .unit) (.br 4 .unit)),
    .br 2 .unit, .br 6 .unit, .br 3 .unit,
    .let₁ (.op .query (.inl .unit)) (.case (.bv 0) (.br 2 .unit) (.br 3 .unit))]⟩

def chainW : Witness chainG BoundCtx.nil chainR exitD where
  entry := unitJump chainR 0 rfl
  block j := Fin.cases
    (Body.let₁ (A := UU) ⟨.op QOp.query (.inr .unit), .op (.inr .unit)⟩
      (Body.case (A := Un) (B := Un) ⟨.bv 0, .bv⟩ (unitJump chainR 1 rfl) (unitJump chainR 4 rfl)))
    (fun k => Fin.cases (unitJump chainR 2 rfl) (fun k => Fin.cases (unitJump chainR 6 rfl)
      (fun k => Fin.cases (unitJump chainR 3 rfl) (fun k => Fin.cases
        (Body.let₁ (A := UU) ⟨.op QOp.query (.inl .unit), .op (.inl .unit)⟩
          (Body.case (A := Un) (B := Un) ⟨.bv 0, .bv⟩ (unitJump chainR 2 rfl) (unitJump chainR 3 rfl)))
        (fun k => k.elim0) k) k) k) k) j

/-- The expected classified graph, with row `3` as the spin. Row `0`'s jump to
`1` now runs both forwards and takes the second exit. Rows `1` and `2` are
dead. -/
def chainCls : FiniteCFG QOp 5 2 0 :=
  ⟨.br 0 .unit, ![.let₁ (.op .query (.inr .unit)) (.case (.bv 0) (.let₁ .unit (.let₁ .unit (.br 6 .unit))) (.br 4 .unit)),
    .let₁ .unit (.br 6 .unit), .br 6 .unit, .br 3 .unit,
    .let₁ (.op .query (.inl .unit)) (.case (.bv 0) (.let₁ .unit (.br 6 .unit)) (.let₁ .unit (.br 3 .unit)))]⟩

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase.DeleteExample

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase.ExpandExample

/-- The silent rows of #8152's `escNorm`: the `inl` and `inr` state rows. -/
abbrev normSilent : Fin 3 → Bool := ![false, true, true]

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase.ExpandExample
