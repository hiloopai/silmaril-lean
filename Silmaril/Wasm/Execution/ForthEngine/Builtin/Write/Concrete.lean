module

public import Silmaril.Wasm.Execution.ForthEngine.Builtin.Write.Defs
public import Silmaril.Wasm.Execution.ForthEngine.Step.Effect

/-! # Memory and frame changes after a successful provider return -/

@[expose] public section
namespace Silmaril.Wasm.Execution.ForthEngine.Builtin.Write

/-- These stores target the VM memory in the provider's **returned** store.
An inaccessible slot yields no completed writeback. -/
def applyMem? (base : Cell) (mi : Core.MemInst) (ys : List Cell) : Option Core.MemInst :=
  Step.writeMem mi (writes base ys)

/-- Scratch local zero keeps the deepest result, if there is one. -/
def applyFrame (f : Core.Frame) : List Cell → Core.Frame
  | [] => f
  | y :: ys => applyFrame (f.setLocal ⟨0⟩ (.i32 y)) ys

end Silmaril.Wasm.Execution.ForthEngine.Builtin.Write
