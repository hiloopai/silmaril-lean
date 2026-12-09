module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.InlineRow.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Inline.Example.Defs

/-! # Two rows with a cross-block jump, one of them inlined

Each block polls. On `inr` it exits with `()`.
- Row `0` is inlined from two segments, `row0 = cons pollSeg (last (pollTo 1))`.
  It polls, and on `inl` polls again. On a second `inl` it jumps to row `1`,
  a cross-block jump.
- Row `1` is `pollTo 0`: it polls and on `inl` jumps back to row `0`.

`twoRow` is that graph. It makes three requests per round, two of them in
row `0`'s block. `threeSplit` is its split normal form: three one-request
blocks in a cycle. `oneRow` is the one-block polling graph of #8030, seen as
a row chain with a single segment.
-/

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase.InlineRowExample

open SSA.FiniteSum (append)
open RunExample (PollOp)
open InlineExample (exitTy pollSeg pollSegW)

local notation "Un" => (Ty.unit : Ty Unit)
local notation "UU" => (Ty.coprod Ty.unit Ty.unit : Ty Unit)

/-- `r := poll(()); case r {_ ⇒ br t ()} {_ ⇒ exit ()}` in a graph of `rows` rows. -/
def pollTo {rows : Nat} (t : Fin rows) : Flat PollOp (rows + 1) 1 :=
  .let₁ (.op .poll .unit) (.case (.bv 0) (.br ⟨t.val, by omega⟩ .unit) (.br (Fin.last rows) .unit))

theorem append_units {rows : Nat} (i : Fin (rows + 1)) : append (fun _ : Fin rows => Un) exitTy i = Un := by
  rcases i with ⟨i, hi⟩
  by_cases h : i < rows
  · have e : (⟨i, hi⟩ : Fin (rows + 1)) = Fin.castAdd 1 ⟨i, h⟩ := rfl
    rw [e, SSA.FiniteSum.append_left]
  · have e : (⟨i, hi⟩ : Fin (rows + 1)) = Fin.natAdd rows ⟨0, by omega⟩ := Fin.ext (by simp; omega)
    rw [e, SSA.FiniteSum.append_right]
    rfl

def pollToW {rows : Nat} (t : Fin rows) :
    Body PollOp (append (fun _ : Fin rows => Un) exitTy) ((BoundCtx.nil : BoundCtx (Ty Unit) 0).snoc Un) (pollTo t) :=
  Body.let₁ (A := UU) ⟨.op PollOp.poll .unit, .op .unit⟩
    (Body.case (A := Un) (B := Un) ⟨.bv 0, .bv⟩ (Body.br _ ⟨.unit, castLD (append_units _).symm .unit⟩)
      (Body.br _ ⟨.unit, castLD (append_units _).symm .unit⟩))

abbrev rowTy : Fin 2 → Ty Unit := fun _ => Un

/-- Row `0`: poll, poll again, then jump to row `1`. -/
def row0 : RowChain PollOp rowTy exitTy Un := .cons Un pollSegW (.last (pollToW 1))

def twoRow : FiniteCFG PollOp 2 1 0 := ⟨.br 0 .unit, ![row0.code, pollTo 0]⟩

def twoRowW : Witness twoRow BoundCtx.nil rowTy exitTy where
  entry := Body.br 0 ⟨.unit, castLD (append_units 0).symm .unit⟩
  block j := Fin.cases row0.codeW (fun k => Fin.cases (pollToW 0) (fun k => k.elim0) k) j

/-- The split normal form: three one-request blocks in a cycle. -/
def threeSplit : FiniteCFG PollOp 3 1 0 := ⟨.br 0 .unit, ![pollTo 1, pollTo 2, pollTo 0]⟩

abbrev splitTy : Fin 3 → Ty Unit := fun _ => Un

def threeSplitW : Witness threeSplit BoundCtx.nil splitTy exitTy where
  entry := Body.br 0 ⟨.unit, castLD (append_units 0).symm .unit⟩
  block j := Fin.cases (pollToW 1) (fun k => Fin.cases (pollToW 2) (fun k => Fin.cases (pollToW 0)
    (fun k => k.elim0) k) k) j

/-- The one-block polling graph as a one-segment row chain. -/
def oneRow : RowChain PollOp ![Un] exitTy Un := .last pollSegW

/-- `threeSplit`'s row `0` as a one-segment row chain. -/
def splitRow : RowChain PollOp splitTy exitTy Un := .last (pollToW 1)

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase.InlineRowExample
