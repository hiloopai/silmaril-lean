module

public import Silmaril.Wasm.Execution.ForthEngine.Step.Defs

/-! The eight individual engine operations. Run and drive compose step. -/

@[expose] public section
namespace Silmaril.Wasm.Execution.ForthEngine.Step

inductive Basic
  | reset
  | append (inst : InstrPair)
  | push (v : Cell)
  | enter (pc : Cell)
  | peek (i : Cell)
  | depth
  | pc
  | step
  deriving DecidableEq, Repr

def Basic.args : Basic → List Cell
  | .append w => [w.1, w.2]
  | .push x | .enter x | .peek x => [x]
  | _ => []

def Basic.body (b : Bounds) (external : Expr) : Basic → Expr
  | .reset => resetBody
  | .append _ => appendBody b
  | .push _ => pushBody b
  | .enter _ => enterBody
  | .peek _ => peekBody
  | .depth => depthBody
  | .pc => pcBody
  | .step => stepBody b external

end Silmaril.Wasm.Execution.ForthEngine.Step
