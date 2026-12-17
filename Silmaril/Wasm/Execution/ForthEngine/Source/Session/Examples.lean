module

meta import Silmaril.Wasm.Execution.ForthEngine.Source.Session.Exec
meta import Silmaril.Wasm.Execution.ForthEngine.Module.Build.Defs
meta import Silmaril.Wasm.Execution.ForthEngine.Providers.Defs
meta import Silmaril.Wasm.Execution.ForthEngine.Words.Link
meta import Silmaril.Wasm.Binary.Core.Decode

/-! # Named Core calls with a compiled program and a two-result provider -/

namespace Silmaril.Wasm.Execution.ForthEngine.Source.Session.Examples

open Core SingleThreaded
open ForthEngine.Session.Engine (Cmd)

private meta def bounds : Bounds := ⟨16, 3, 2⟩

private meta def start (registered : Bool) : Option (Entry.Ready Empty) := do
  let dict : Entry.Ready Empty ← ForthFunctions.start? neverFail 64 ⟨{}, Providers.module .signed, []⟩
  let addresses ← Words.resolveAll? dict.store
    (fun name => if name == "dict" then some dict.instance_ else none) Providers.table
  let bytes ← (Module.emit bounds Providers.table registered).toOption
  let m ← Binary.Core.decode? bytes
  ForthFunctions.start? neverFail 64 ⟨dict.store, m, addresses.map .func⟩

private meta def calls (mi : ModuleInst) (s : Store Empty) (checks : List (Cmd × Val)) :
    Option (Store Empty) := do
  let mut store := s
  for (cmd, expected) in checks do
    let (next, result) ← ForthEngine.Session.call? neverFail 1024 mi store cmd.encode
    guard (result == .done (.values [expected]))
    store := next
  return store

-- Re-enter the same resident word. A full stack interrupts the second
-- batch after its first push. Make room with NIP, then retry only the suffix.
private meta def reuse (registered : Bool) : Option Unit := do
  let r ← (compile Providers.table ": split /mod ; : prune nip ;" bounds.code.toNat).toOption
  let ready ← start registered
  let mi := ready.instance_
  let setup := setup? neverFail 512 mi
  let (s, .ready) ← setup ready.store (prepare r registered) | none
  let first ← enter? r (some "SPLIT") [28, 5]
  let (s, .ready) ← setup s first | none
  let s ← calls mi s [(.run 1, .i32 0), (.drive, .i32 1),
    (.basic (.peek 0), .i64 5), (.basic (.peek 1), .i64 3)]
  let second ← enter? r (some "split") [17, 4]
  let (s, .stopped reply pending) ← setup s second | none
  guard (reply == .done (Run.status Status.dataLimit.code) && pending == second.drop 1)
  let s ← calls mi s [(.basic .depth, .i32 3), (.basic (.peek 0), .i64 17)]
  let prune ← enter? r (some "prune") []
  let (s, .ready) ← setup s prune | none
  let s ← calls mi s [(.drive, .i32 1)]
  let (s, .ready) ← setup s pending | none
  let _ ← calls mi s [(.drive, .i32 1), (.basic .depth, .i32 3),
    (.basic (.peek 0), .i64 4), (.basic (.peek 1), .i64 1), (.basic (.peek 2), .i64 3)]
  return ()

#guard (reuse false).isSome
#guard (reuse true).isSome

-- Direct mode has no initializer. Then the actual provider traps on
-- division by zero. Both replies stop the batch before its final reset.
private meta def abrupt : Option Unit := do
  let r ← (compile Providers.table "/mod" bounds.code.toNat).toOption
  let ready ← start false
  let mi := ready.instance_
  let setup := setup? neverFail 512 mi
  let args ← enter? r none [17, 0]
  guard (enter? r (some "missing") [1]).isNone
  guard (setup? neverFail 0 mi ready.store (load r)).isNone
  let (s, .ready) ← setup ready.store (load r ++ args) | none
  let absent : List Cmd := [.initialize, .basic .reset]
  let (s, rejected) ← setup s absent
  guard (rejected == .stopped .rejected absent)
  let invoke : List Cmd := [.basic .step, .basic .reset]
  let (s, trapped) ← setup s invoke
  guard (trapped == .stopped (.done .trap) invoke)
  let _ ← calls mi s [(.basic .pc, .i32 0), (.basic .depth, .i32 2),
    (.basic (.peek 0), .i64 0), (.basic (.peek 1), .i64 17)]
  return ()

#guard abrupt.isSome

end Silmaril.Wasm.Execution.ForthEngine.Source.Session.Examples
