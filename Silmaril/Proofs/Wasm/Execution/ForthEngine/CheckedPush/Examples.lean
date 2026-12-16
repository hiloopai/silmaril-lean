module

import Silmaril.Wasm.Execution.ForthEngine.CheckedPush.Thms
meta import Silmaril.Wasm.Execution.ForthEngine.CheckedPush.Spec
meta import Silmaril.Wasm.Binary.Core.Decode
meta import Silmaril.Wasm.Execution.ForthEngine.Session.Exec

/-! # Executable checks of the same binary on a resident one-page memory -/

namespace Silmaril.Proofs.Wasm.Execution.ForthEngine.CheckedPush.Examples

open Silmaril.Wasm Silmaril.Wasm.Execution.Core Silmaril.Wasm.SingleThreaded
  Silmaril.Wasm.Execution.ForthEngine Silmaril.Wasm.Execution.ForthEngine.CheckedPush
  Silmaril.Wasm.Logic.Words

/-- Resume the real Core runner after each reply. Seeding the exported
depth tests the last slot and the first out-of-bounds slot directly. -/
private meta def probe (seed : Cell) (qs : List (Cell × Cell)) : Option (List Result × Cell × Cell) := do
  let m ← Binary.Core.decode? bytes
  let ready ← Execution.ForthFunctions.start? neverFail 16 (⟨{}, m, []⟩ : Entry.ModuleInput Empty)
  let mem ← ready.store.mems[0]?
  let s := ready.store.setMem 0 { mem with bytes := wr mem.bytes Header.sp.offset seed }
  let requests := qs.map fun (limit, v) => (⟨"push", [.i32 limit, .i32 v]⟩ : Session.Request)
  let (t, replies) ← Session.run? neverFail 64 ready.instance_ s requests
  let results ← replies.mapM fun | .done r => some r | .rejected => none
  let final ← t.mems[0]?
  return (results, depth final.bytes, wd final.bytes (Loc.slot .data seed).address)

#guard probe 0 [(0, 22), (1, 33), (1, 44)] ==
  some ([.values [.i32 (-4)], .values [.i32 0], .values [.i32 (-4)]], 1, 33)

#guard probe 4094 [(4096, 17), (4096, 18), (4095, 19)] ==
  some ([.values [.i32 0], .trap, .values [.i32 (-4)]], 4095, 17)

end Silmaril.Proofs.Wasm.Execution.ForthEngine.CheckedPush.Examples
