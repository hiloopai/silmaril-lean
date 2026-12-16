module

import Silmaril.Wasm.Execution.ForthEngine.Step.Execution.Thms
import Silmaril.Wasm.SingleThreaded.Exec.InterpTyped
meta import Silmaril.Wasm.Execution.ForthEngine.Step.Command
meta import Silmaril.Wasm.SingleThreaded.Exec.InterpTyped

/-! Exercise a page boundary without allocating a large test program. -/

namespace Silmaril.Wasm.Execution.ForthEngine.Step

open Core SingleThreaded

/-- A legal header for a full page of zero data cells. -/
private def full (twoPages : Bool) : Option (Store Nat) := do
  let bytes ← Execution.Memory.store ⟨Array.replicate 65536 0⟩ Header.sp.offset
    (count := 4) (4095 : Cell)
  return { mems := [⟨⟨.i32, ⟨1, some (if twoPages then 2 else 1)⟩⟩, bytes⟩] }

private def check (s : Store Nat) (oracle : GrowOracle) (b : Bounds)
    (op : Basic) (expected : Val) : Option (Store Nat) :=
  let f := Frame.forCall { mems := [0] } (op.args.map Val.i32) []
  let (out, stopped) := Exec.runI oracle 500 ⟨s, f, expression (op.body b [])⟩
  if stopped && out.outcome? == some (.values [expected]) then some out.store else none

private def refusal (twoPages : Bool) : Option Bool := do
  let s ← full twoPages
  let t ← check s neverFail ⟨0, 4095, 0⟩ (.push 42) (.i32 Status.dataLimit.code)
  let t ← check t (fun _ _ _ _ => twoPages) .growing (.push 42) (.i32 Status.allocation.code)
  let old ← s.mems[0]?
  let refused ← t.mems[0]?
  unless refused.bytes == old.bytes do return false
  if !twoPages then return true
  let u ← check t neverFail .growing (.push 42) (.i32 0)
  let u ← check u neverFail .growing (.peek 0) (.i64 42)
  let u ← check u neverFail .growing .depth (.i32 4096)
  let u ← check u neverFail .growing .reset (.i32 0)
  let u ← check u neverFail .growing .depth (.i32 0)
  let after ← u.mems[0]?
  return after.pages == 2

-- One page forces refusal even under neverFail. Two permit a successful
-- retry after an oracle refusal. Reset retains the additional page.
#guard refusal false == some true
#guard refusal true == some true

end Silmaril.Wasm.Execution.ForthEngine.Step
