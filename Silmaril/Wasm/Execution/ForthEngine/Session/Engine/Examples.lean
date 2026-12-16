module

public import Silmaril.Wasm.Execution.ForthEngine.Session.Engine.Thms
public import Silmaril.Wasm.Execution.ForthEngine.Session.Adequacy
public import Silmaril.Wasm.Execution.ForthEngine.Run.Examples.Defs

/-! # Repeated calls to the stateful Core loop fixture -/

@[expose] public section
namespace Silmaril.Wasm.Execution.ForthEngine.Session.Engine.Examples

open Core SingleThreaded SingleThreaded.Det
open ForthEngine.Run (status)

def input : Entry.ModuleInput Empty := ⟨{}, ForthEngine.Run.Examples.fixture, []⟩

/-- The fixture exports the two loop wrappers and a global counter. -/
def commands : List Cmd := [.initialize, .run 0, .run 2, .drive, .run 10, .drive, .run 0]

def replies : List Reply :=
  [.rejected, .done (status 0), .done (status 0), .done (status 1), .done (status (-3)),
    .done .trap, .done (status 0)]

theorem resume : trace? neverFail 16 256 input (commands.map Cmd.encode) = some replies :=
  by decide +kernel

theorem resume_core :
    ∃ ready t, Loaded (profile neverFail) noHost input ready ∧
      Session.Run (Call (profile neverFail) noHost ready.instance_) ready.store
        (commands.map Cmd.encode) t replies :=
  trace?_sound (by constructor <;> simp [input]) resume

theorem immediate_order (op imm : Cell) :
    (Cmd.basic (.append (op, imm))).encode = ⟨"append", [.i32 op, .i32 imm]⟩ := rfl

end Silmaril.Wasm.Execution.ForthEngine.Session.Engine.Examples
