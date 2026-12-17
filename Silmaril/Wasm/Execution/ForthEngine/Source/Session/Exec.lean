module

public import Silmaril.Wasm.Execution.ForthEngine.Source.Session.Defs
public import Silmaril.Wasm.Execution.ForthEngine.Session.Exec

/-! # Issue a setup batch to an instantiated Core module -/

@[expose] public section
namespace Silmaril.Wasm.Execution.ForthEngine.Source.Session

/-- The budget is per Core invocation. Use the returned store for the next
batch or for ordinary `run`, `drive` and stack inspection calls. -/
def setup? {H : Type} (o : SingleThreaded.GrowOracle) (fuel : Nat) (mi : Core.ModuleInst)
    (s : Core.Store H) (cs : List ForthEngine.Session.Engine.Cmd) : Option (Core.Store H × Outcome) :=
  submit? (fun u c => ForthEngine.Session.call? o fuel mi u c.encode) s cs

end Silmaril.Wasm.Execution.ForthEngine.Source.Session
