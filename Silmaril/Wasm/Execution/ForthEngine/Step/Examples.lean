module

import Silmaril.Wasm.Execution.ForthEngine.Step.Thms
import Silmaril.Wasm.SingleThreaded.Exec.InterpTyped
meta import Silmaril.Wasm.Execution.ForthEngine.Step.Command
meta import Silmaril.Wasm.SingleThreaded.Exec.InterpTyped

/-! Execute the generated Core bodies against one resident store. -/

namespace Silmaril.Wasm.Execution.ForthEngine.Step

open Core SingleThreaded

private def initial : Store Nat where
  mems := [⟨⟨.i32, ⟨1, some 1⟩⟩, ⟨Array.replicate 65536 0⟩⟩]

private def exercise (b : Bounds) (script : List (Basic × Val)) : Bool := Id.run do
  let mut store := initial
  for (cmd, expected) in script do
    let f := Frame.forCall { mems := [0] } (cmd.args.map Val.i32) []
    let code := cmd.body b (answer .unavailable)
    let (out, stopped) := Exec.runI neverFail 500 ⟨store, f, expression code⟩
    unless stopped && out.outcome? == some (.values [expected]) do return false
    store := out.store
  return true

-- Call the resident square word twice. A failed first attempt retains the
-- return address and PC so the client can supply the missing input and resume.
#guard exercise ⟨5, 2, 1⟩ [
  (.append (Op.call.tag, 2), .i32 0), (.append (Op.halt.tag, 0), .i32 0),
  (.append (Op.dup.tag, 0), .i32 0), (.append (Op.mul.tag, 0), .i32 0),
  (.append (Op.ret.tag, 0), .i32 0), (.append (0, 0), .i32 (-6)),
  (.step, .i32 0), (.step, .i32 (-3)), (.pc, .i32 2),
  (.push (-3), .i32 0), (.step, .i32 0), (.step, .i32 0), (.step, .i32 0),
  (.step, .i32 1), (.peek 0, .i64 9), (.enter 0, .i32 0),
  (.step, .i32 0), (.step, .i32 0), (.step, .i32 0), (.step, .i32 0),
  (.step, .i32 1), (.peek 0, .i64 81), (.depth, .i32 1)]

-- Signed quotient overflow preserves both operands. Missing and all-ones
-- cells have distinct i64 encodings. Reset makes stale records inaccessible.
#guard exercise .growing [
  (.append (Op.div.tag, 0), .i32 0), (.push 0x80000000, .i32 0), (.push (-1), .i32 0),
  (.step, .i32 (-10)), (.peek 0, .i64 0xffffffff), (.peek 1, .i64 0x80000000),
  (.peek 2, .i64 (-1)), (.reset, .i32 0), (.peek 0, .i64 (-1)), (.step, .i32 (-1))]

end Silmaril.Wasm.Execution.ForthEngine.Step
