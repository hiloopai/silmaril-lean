module

public import Silmaril.Wasm.Execution.ForthEngine.Builtin.Write.Defs

/-! # Passing inputs from the private Forth stack to an imported word -/

@[expose] public section
namespace Silmaril.Wasm.Execution.ForthEngine.Builtin.Read

/-- Push the deepest argument first, so it becomes parameter zero of the callee.
The interpreter checks the depth before executing these loads. -/
def emit (inputs : Nat) : Expr :=
  (List.range inputs).flatMap fun i => (Step.Term.slot .data (Write.slot inputs i)).emit

/-- The Forth view of the input slice, with the top cell first. -/
def cells (base : Cell) (im : Image) (inputs : Nat) : List Cell :=
  ((List.range inputs).map fun i => im (.slot .data (base + BitVec.ofNat 32 i))).reverse

end Silmaril.Wasm.Execution.ForthEngine.Builtin.Read
