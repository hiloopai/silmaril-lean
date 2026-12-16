module

public import Silmaril.Wasm.Execution.ForthEngine.Step.Execution.Defs
public import Silmaril.Wasm.Execution.ForthEngine.Machine.Image.Defs
public import Silmaril.Wasm.Execution.ForthEngine.Memory.Defs

/-! # Single-command observations of the list machine -/

@[expose] public section
namespace Silmaril.Wasm.Execution.ForthEngine.Step

/-- Source computation, independent of the resident image and the command emitter.
A builtin may finish locally at preflight or issue an external request. -/
def Basic.source (b : Bounds) (env : Machine.Env) (q : Machine.State) :
    Basic → Machine.Action ⊕ Core.Val
  | .reset => .inl (.done (Machine.reset, .ok))
  | .append w => .inl (.done (Machine.append b env q w))
  | .push x => .inl (.done (Machine.push b env q x))
  | .enter x => .inl (.done (Machine.enter q x))
  | .peek i => .inr (.i64 (Machine.peek q i))
  | .depth => .inr (.i32 (BitVec.ofNat 32 q.data.length))
  | .pc => .inr (.i32 q.pc)
  | .step => .inl (Machine.openStep b env q)

/-- The two representation relations and the bounds needed to reuse the
memory and logical state as the input to another command. -/
structure Resident (b : Bounds) (mi : Core.MemInst) (im : Image) (q : Machine.State) : Prop where
  memory : Memory.Rep mi im
  state : Machine.Rep im q
  fits : Machine.Fits b q
  space : Memory.pagesFor q.size ≤ mi.pages

end Silmaril.Wasm.Execution.ForthEngine.Step
