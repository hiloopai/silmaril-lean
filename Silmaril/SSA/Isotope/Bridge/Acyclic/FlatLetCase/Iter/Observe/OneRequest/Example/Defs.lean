module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.OneRequest.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Run.Example.Defs

/-! # Closed polling graphs: a three-block phase chain and one block

Both graphs are original flat graphs with no captured variables, block
parameters `unit`, and one exit of type `unit`. Each block polls `()`. On an
`inl` reply it jumps to the next block; on `inr y` it exits immediately
with `y`.

- `poll3G`: three blocks `0 → 1 → 2 → 0`, so one cycle polls up to three
  times.
- `poll1G`: one block that jumps back to itself.
-/

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase.OneRequestExample

open RunExample (PollOp)

local notation "Un" => (Ty.unit : Ty Unit)
local notation "UU" => (Ty.coprod Ty.unit Ty.unit : Ty Unit)

/-- Poll; on `inl` jump to `next`, on `inr y` exit with `y`. -/
def pollBlock {blocks : Nat} (next : Fin (blocks + 1)) : Flat PollOp (blocks + 1) 1 :=
  .let₁ (.op .poll .unit) (.case (.bv 0) (.br next .unit) (.br (Fin.last blocks) (.bv 0)))

abbrev row3 : Fin 3 → Ty Unit := fun _ => Un
abbrev row1 : Fin 1 → Ty Unit := fun _ => Un

/-- The three-block chain: block `j` jumps to block `j + 1 mod 3`. -/
def poll3G : FiniteCFG PollOp 3 1 0 :=
  ⟨.br 0 .unit, fun j => pollBlock ⟨(j.val + 1) % 3, by omega⟩⟩

/-- The one-block loop. -/
def poll1G : FiniteCFG PollOp 1 1 0 := ⟨.br 0 .unit, fun _ => pollBlock 0⟩

/-- A polling block is well typed for any local target of parameter type `unit`. -/
def pollBlockW {blocks : Nat} (R : Fin blocks → Ty Unit) (next : Fin (blocks + 1))
    (hn : SSA.FiniteSum.append R (fun _ : Fin 1 => Un) next = Un) (A : Ty Unit) :
    Body PollOp (SSA.FiniteSum.append R (fun _ : Fin 1 => Un)) ((BoundCtx.nil : BoundCtx (Ty Unit) 0).snoc A)
      (pollBlock next) :=
  Body.let₁ (A := UU) ⟨.op PollOp.poll .unit, .op .unit⟩
    (Body.case (A := Un) (B := Un) ⟨.bv 0, .bv⟩ (Body.br next ⟨.unit, castLD hn.symm .unit⟩)
      (Body.br (Fin.last blocks) ⟨.bv 0, by
        have : SSA.FiniteSum.append R (fun _ : Fin 1 => Un) (Fin.last blocks) = Un := by
          simp [SSA.FiniteSum.append, Fin.last, Fin.addCases]
        exact castLD this.symm .bv⟩))

theorem append_row3 (j : Fin 4) : SSA.FiniteSum.append row3 (fun _ : Fin 1 => Un) j = Un := by
  fin_cases j <;> rfl

theorem append_row1 (j : Fin 2) : SSA.FiniteSum.append row1 (fun _ : Fin 1 => Un) j = Un := by
  fin_cases j <;> rfl

def poll3W : Witness poll3G BoundCtx.nil row3 (fun _ => Un) where
  entry := Body.br (0 : Fin 4) ⟨.unit, castLD (append_row3 0).symm .unit⟩
  block _ := pollBlockW row3 _ (append_row3 _) Un

def poll1W : Witness poll1G BoundCtx.nil row1 (fun _ => Un) where
  entry := Body.br (0 : Fin 2) ⟨.unit, castLD (append_row1 0).symm .unit⟩
  block _ := pollBlockW row1 0 (append_row1 0) Un

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase.OneRequestExample
