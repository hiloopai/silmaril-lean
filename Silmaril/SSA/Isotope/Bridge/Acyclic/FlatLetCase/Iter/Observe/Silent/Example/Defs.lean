module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Silent.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.InlineRow.Example.Defs

/-! # A silent forwarding chain before a visible request

`silG` has three rows. On `inr`, every poll exits with `()`.
- **Row `0` (silent)** forwards `inl ()` to row `1`.
- **Row `1` (silent)** cases on its parameter, of type `unit + unit`;
  both branches jump to row `2`. This is a pure branch, not a request.
- **Row `2` (visible)** polls, and on `inl` polls again.

The entry jumps to row `0`. The ranks are `2, 1, 0`.

`onePoll` is the same program with the silent rows inlined into its entry,
`let () ; let inl () ; case … { br 0 () } { br 0 () }`, and the single
polling row.
-/

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase.SilentExample

open SSA.FiniteSum (append)
open RunExample (PollOp)
open InlineExample (exitTy)
open InlineRowExample (pollTo pollToW append_units)

local notation "Un" => (Ty.unit : Ty Unit)
local notation "UU" => (Ty.coprod Ty.unit Ty.unit : Ty Unit)

abbrev silR : Fin 3 → Ty Unit := ![Un, UU, Un]

/-- Row `0`, silent: forward `inl ()` to row `1`. -/
def fwd : Flat PollOp (3 + 1) 1 := .br 1 (.inl .unit)

/-- Row `1`, silent: a pure case; both branches reach row `2`. -/
def split : Flat PollOp (3 + 1) 1 := .case (.bv 0) (.br 2 .unit) (.br 2 .unit)

def silG : FiniteCFG PollOp 3 1 0 := ⟨.br 0 .unit, ![fwd, split, pollTo 2]⟩

/-- The ranks: `2, 1, 0`. -/
abbrev rank : Fin 3 → Nat := ![2, 1, 0]

theorem append_silR_0 : append silR exitTy 0 = Un := rfl
theorem append_silR_1 : append silR exitTy 1 = UU := rfl
theorem append_silR_2 : append silR exitTy 2 = Un := rfl
theorem append_silR_3 : append silR exitTy 3 = Un := rfl

def silW : Witness silG BoundCtx.nil silR exitTy where
  entry := Body.br 0 ⟨.unit, castLD append_silR_0.symm .unit⟩
  block j := Fin.cases (Body.br 1 ⟨.inl .unit, castLD append_silR_1.symm (.inl (B := Un) .unit)⟩)
    (fun k => Fin.cases
      (Body.case (A := Un) (B := Un) ⟨.bv 0, .bv⟩ (Body.br 2 ⟨.unit, castLD append_silR_2.symm .unit⟩)
        (Body.br 2 ⟨.unit, castLD append_silR_2.symm .unit⟩))
      (fun k => Fin.cases
        (Body.let₁ (A := UU) ⟨.op PollOp.poll .unit, .op .unit⟩
          (Body.case (A := Un) (B := Un) ⟨.bv 0, .bv⟩ (Body.br 2 ⟨.unit, castLD append_silR_2.symm .unit⟩)
            (Body.br 3 ⟨.unit, castLD append_silR_3.symm .unit⟩)))
        (fun k => k.elim0) k) k) j

/-- The entry after inlining both silent rows, against the one polling row. -/
def onePollEntry : Flat PollOp (1 + 1) 0 :=
  .let₁ .unit (.let₁ (.inl .unit) (.case (.bv 0) (.br 0 .unit) (.br 0 .unit)))

def onePoll : FiniteCFG PollOp 1 1 0 := ⟨onePollEntry, ![pollTo 0]⟩

def onePollW : Witness onePoll BoundCtx.nil (fun _ => Un) exitTy where
  entry := Body.let₁ (A := Un) ⟨.unit, .unit⟩ (Body.let₁ (A := UU) ⟨.inl .unit, .inl .unit⟩
    (Body.case (A := Un) (B := Un) ⟨.bv 0, .bv⟩ (Body.br 0 ⟨.unit, castLD (append_units 0).symm .unit⟩)
      (Body.br 0 ⟨.unit, castLD (append_units 0).symm .unit⟩)))
  block j := Fin.cases (pollToW 0) (fun k => k.elim0) j

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase.SilentExample
