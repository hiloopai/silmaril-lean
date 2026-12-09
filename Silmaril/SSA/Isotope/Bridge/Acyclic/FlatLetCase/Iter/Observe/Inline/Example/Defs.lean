module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Inline.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Run.Example.Defs

/-! # Polling up to twice per iteration in one flat block

`pollSeg` polls. On `inl` it continues (label `0`); on `inr` it exits with
`()`. The chains below inline copies of it into one block.
- `one`: one segment, so the block is `pollSeg` itself, a one-request block.
- `two`: two segments. The inlined block `twoBlock` polls, and on `inl`
  polls again before looping. It makes two requests per iteration and is
  not a one-request block.

`splitTwo` is the split normal form of `two`: two one-request blocks, each
continuing to the other.
-/

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase.InlineExample

open SSA.FiniteSum (append)
open RunExample (PollOp)

local notation "Un" => (Ty.unit : Ty Unit)
local notation "UU" => (Ty.coprod Ty.unit Ty.unit : Ty Unit)

/-- The single exit carries `()`. -/
abbrev exitTy : Fin 1 → Ty Unit := ![Un]

/-- `r := poll(()); case r {_ ⇒ br 0 ()} {_ ⇒ br 1 ()}`. -/
def pollSeg : Flat PollOp (1 + 1) 1 := .let₁ (.op .poll .unit) (.case (.bv 0) (.br 0 .unit) (.br 1 .unit))

theorem append_seg (i : Fin (1 + 1)) : append ![Un] exitTy i = Un := by
  fin_cases i <;> rfl

def pollSegW : Body PollOp (append ![Un] exitTy) ((BoundCtx.nil : BoundCtx (Ty Unit) 0).snoc Un) pollSeg :=
  Body.let₁ (A := UU) ⟨.op PollOp.poll .unit, .op .unit⟩
    (Body.case (A := Un) (B := Un) ⟨.bv 0, .bv⟩ (Body.br 0 ⟨.unit, castLD (append_seg 0).symm .unit⟩)
      (Body.br 1 ⟨.unit, castLD (append_seg 1).symm .unit⟩))

def one : SegChain PollOp exitTy Un Un := .last pollSegW

def two : SegChain PollOp exitTy Un Un := .cons Un pollSegW (.last pollSegW)

/-- The inlined two-request block, written out. -/
def twoBlock : Flat PollOp (1 + 1) 1 :=
  .let₁ (.op .poll .unit)
    (.case (.bv 0) (.let₁ .unit (.let₁ (.op .poll .unit) (.case (.bv 0) (.br 0 .unit) (.br 1 .unit)))) (.br 1 .unit))

/-- The split normal form: two one-request blocks, each continuing to the other. -/
def splitTwo : FiniteCFG PollOp 2 1 0 :=
  ⟨.br 0 .unit, fun j => .let₁ (.op .poll .unit)
    (.case (.bv 0) (.br ⟨(j.val + 1) % 2, by omega⟩ .unit) (.br 2 .unit))⟩

abbrev splitRow : Fin 2 → Ty Unit := fun _ => Un

theorem append_splitRow (i : Fin 3) : append splitRow exitTy i = Un := by
  fin_cases i <;> rfl

def splitTwoW : Witness splitTwo BoundCtx.nil splitRow exitTy where
  entry := Body.br 0 ⟨.unit, castLD (append_splitRow 0).symm .unit⟩
  block _ := Body.let₁ (A := UU) ⟨.op PollOp.poll .unit, .op .unit⟩
    (Body.case (A := Un) (B := Un) ⟨.bv 0, .bv⟩
      (Body.br _ ⟨.unit, castLD (append_splitRow _).symm .unit⟩)
      (Body.br 2 ⟨.unit, castLD (append_splitRow 2).symm .unit⟩))

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase.InlineExample
