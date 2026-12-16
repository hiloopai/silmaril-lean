module

public import Silmaril.Wasm.Execution.ForthEngine.Module.Build.Defs
public import Silmaril.Wasm.Execution.ForthEngine.Session.Exec
public import Silmaril.Wasm.Execution.ForthEngine.Session.Engine.Defs
public import Silmaril.Wasm.Binary.Core.Decode
meta import Silmaril.Wasm.Execution.ForthEngine.Module.Build.Defs
meta import Silmaril.Wasm.Execution.ForthEngine.Session.Exec
meta import Silmaril.Wasm.Execution.ForthEngine.Session.Engine.Defs
meta import Silmaril.Wasm.Binary.Core.Decode

/-! # Exercise both emitted Core interfaces without providers -/

@[expose] public section
namespace Silmaril.Wasm.Execution.ForthEngine.Session.Engine.Smoke

open Core SingleThreaded
open ForthEngine.Run (status)

/-- After the underflow, pushing the missing operand permits a retry
at the same PC. Initializing again must leave the stack untouched. -/
def requests : List Request :=
  [⟨"missing", []⟩, ⟨"append", [.i32 1]⟩, ⟨"push", [.i64 2]⟩, ⟨"initialize", [.i32 0]⟩] ++
    [Cmd.initialize, .basic (.append (Op.add.tag, 0)), .basic (.append (Op.halt.tag, 0)),
      .basic (.push 40), .initialize, .run 1, .basic .pc, .basic (.push 2), .run 1,
      .drive, .basic (.peek 0), .basic .reset, .basic .depth].map Cmd.encode

def expected (reg : Bool) : List Reply :=
  let ok := Reply.done (status 0)
  let init := if reg then ok else .rejected
  [.rejected, .rejected, .rejected, .rejected, init, ok, ok, ok, init,
    .done (status Status.underflow.code), ok, ok, ok, .done (status 1),
    .done (.values [.i64 42]), ok, ok]

/-- Read back the actual encoded module and instantiate once. -/
def exercise (reg : Bool) : Option (List Reply) := do
  let bs ← (Module.emit ⟨2, 2, 1⟩ [] reg (some 1)).toOption
  let m ← Binary.Core.decode? bs
  trace? neverFail 128 4096 (⟨{}, m, []⟩ : Entry.ModuleInput Empty) requests

def passes (reg : Bool) : Bool := exercise reg == some (expected reg)

#guard passes false
#guard passes true

end Silmaril.Wasm.Execution.ForthEngine.Session.Engine.Smoke
