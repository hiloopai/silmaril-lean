module

public import Silmaril.Wasm.Component.ForthEngine.Surface.Defs
public import Silmaril.Wasm.Component.Reference.DirectLift.Session.Defs
public import Silmaril.Wasm.Execution.ForthEngine.Session.Defs

/-! # Two views of the same resident Forth request -/

@[expose] public section
namespace Silmaril.Wasm.ForthEngineComponent
open Component Component.Reference Execution.Core

/-- Dictionary functions are part of the typed Core store. They impose
no host-import arity limit at the Component boundary. -/
def scalar (registered : Bool) (addr : Method → Nat) (s : Store Nat) : Game.ScalarInstance :=
  ⟨[], (Method.all registered).map (fun e => fnOf e.export_.ty.flat),
    (Method.all registered).map addr, s⟩

def Input.request {registered : Bool} (q : Input registered) : Execution.ForthEngine.Session.Request :=
  ⟨q.method.name, q.args.map Execution.Core.Val.i32⟩

def Input.named {registered : Bool} (q : Input registered) : DirectLift.Session.Named :=
  (q.method.name, (q.args.map Component.Val.u32).map toRefVal)

end Silmaril.Wasm.ForthEngineComponent
