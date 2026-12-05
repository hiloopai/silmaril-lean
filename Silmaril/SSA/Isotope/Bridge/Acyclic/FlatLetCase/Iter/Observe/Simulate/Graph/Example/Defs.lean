module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Simulate.Example.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Run.Example.Defs

/-! # A parity-tracking polling graph

`parityG` is the original flat graph with one captured `x : unit` and one
block with parameter `s : unit + unit`. The entry jumps to the block with
`inl ()`. The block polls `x`. On `inl` it jumps back with the flipped
parity, and on `inr y` it exits with `y`. It is compared with
`RunExample.pollG`, whose block jumps back with the captured `x`.

`pollGBody` and `parityGBody` are the loop-free LetCase bodies of the two
compiled loops: a dispatch on the packed state `R + empty`, then the
block's code. `parityQ` forgets the parity: `inl _ ↦ inl ()`.
-/

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase.SimulateExample

open RunExample (PollOp)

local notation "LTm" => LetCase.LocallyNameless.Tm Empty PollOp
local notation "Un" => (Ty.unit : Ty Unit)

/-- Block parameter rows of the parity graph. -/
abbrev parRow : Fin 1 → Ty Unit := fun _ => Par

/-- Poll the captured `x`, keeping a parity bit in the block parameter. -/
def parityG : FiniteCFG PollOp 1 1 1 :=
  ⟨.br 0 (.inl .unit),
    fun _ => .let₁ (.op .poll (.bv 1)) (.case (.bv 0) (.br 0 (.case (.bv 2) (.inr .unit) (.inl .unit))) (.br 1 (.bv 0)))⟩

/-- `parityG` is well typed. -/
def parityW : Witness parityG (BoundCtx.nil.snoc Un) parRow (fun _ => Un) where
  entry := Body.br (L := SSA.FiniteSum.append parRow (fun _ : Fin 1 => Un)) (γ := BoundCtx.nil.snoc Un) (0 : Fin 2)
    ⟨.inl .unit, .inl (B := Un) .unit⟩
  block _ := Body.let₁ (L := SSA.FiniteSum.append parRow (fun _ : Fin 1 => Un)) (γ := (BoundCtx.nil.snoc Un).snoc Par)
    (A := .coprod Un Un) ⟨.op PollOp.poll (.bv 1), .op .bv⟩
    (Body.case (L := SSA.FiniteSum.append parRow (fun _ : Fin 1 => Un)) (A := Un) (B := Un) ⟨.bv 0, .bv⟩
      (Body.br (L := SSA.FiniteSum.append parRow (fun _ : Fin 1 => Un))
        (γ := (((BoundCtx.nil.snoc Un).snoc Par).snoc (.coprod Un Un)).snoc Un) (0 : Fin 2)
        ⟨.case (.bv 2) (.inr .unit) (.inl .unit), .case (A := Un) (B := Un) .bv (.inr .unit) (.inl .unit)⟩)
      (Body.br (L := SSA.FiniteSum.append parRow (fun _ : Fin 1 => Un))
        (γ := (((BoundCtx.nil.snoc Un).snoc Par).snoc (.coprod Un Un)).snoc Un) (1 : Fin 2) ⟨.bv 0, .bv⟩))

/-- The packed state of `pollG` and the packed exit type of both graphs. -/
abbrev P0 : Ty Unit := .coprod Un .empty

/-- The packed state of `parityG`. -/
abbrev Pp : Ty Unit := .coprod Par .empty

/-- The compiled loop body of `pollG`, over `x` and the packed state. -/
abbrev pollGBody : LTm 2 :=
  .case (.bv 0) (.let₁ (.op .poll (.bv 2)) (.case (.bv 0) (.inr (.inl (.bv 4))) (.inl (.inl (.bv 0)))))
    (.abort (.bv 0))

/-- The compiled loop body of `parityG`, over `x` and the packed state. -/
abbrev parityGBody : LTm 2 :=
  .case (.bv 0)
    (.let₁ (.op .poll (.bv 2))
      (.case (.bv 0) (.inr (.inl (.case (.bv 2) (.inr .unit) (.inl .unit)))) (.inl (.inl (.bv 0)))))
    (.abort (.bv 0))

/-- Forget the parity: the packed state map into `pollG`'s packed state. -/
abbrev parityQ : LTm 2 := .case (.bv 0) (.inl .unit) (.inr (.bv 0))

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase.SimulateExample
