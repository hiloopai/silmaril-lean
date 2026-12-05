module

import all Init.Data.Repr
import Silmaril.Servers.Redis.ClockedTransaction.Watch.Wire.Thms
import Silmaril.Servers.Redis.ClockedTransaction.Watch.Wire.Overlap.Thms
import Silmaril.Servers.Redis.ClockedTransaction.Watch.Wire.Resp2.Thms

namespace Silmaril.Servers.Redis.ClockedTransaction.Watch.Wire

open ClockedSession.Wire (Schedule call?)
open Data (Limits)
open Lifetime (Millis)
open ListArgv (ascii)

set_option maxRecDepth 4096

private def t10 : Millis := ⟨10, by decide⟩
private def t11 : Millis := ⟨11, by decide⟩
private def key : Key := ascii "k"
private def live : Data.ClockedStore.Entry := ⟨.string (ascii "same"), none⟩
private def deadline : Data.ClockedStore.Entry := { live with deadline := some t10 }

private def server (now : Millis) (seed : Data.ClockedStore.Entry := live) : ClockedSession.Server :=
  .init now 2 fun k => if k = key then some seed else none

private instance : Inhabited Observation := ⟨⟨.advance t10, ⟨none, [], [], .start (server t10)⟩⟩⟩

private def client (id : Nat) (inputs : List (Nat × Bytes)) : ClientLog :=
  ⟨id, inputs.flatMap Prod.snd,
    inputs.map fun (occurrence, _) => ⟨occurrence, 2 * occurrence, 2 * occurrence + 1⟩⟩

private def inline (id : Nat) (inputs : List (Nat × String)) : ClientLog :=
  client id (inputs.map fun (occurrence, body) => (occurrence, ascii (body ++ "\r\n")))

private def indices (ids : List Nat) : List (ClockedSession.Event Nat) → Schedule
  | [] => []
  | .call id :: rest =>
    let index := ids.findIdx (· == id)
    .call index :: indices (ids.eraseIdx index) rest
  | .advance now :: rest => .advance now :: indices ids rest
  | .sample db k :: rest => .sample db k :: indices ids rest

private def supplied (clients : List ClientLog) (order : List (ClockedSession.Event Nat)) : Schedule :=
  indices (clients.flatMap fun c => c.slots.map WireHistory.Slot.id) order

private def status (value : Except Exclusion Outcome) : Except Exclusion Unit := value.map fun _ => ()
private def checkedStatus (value : Except Resp2.Exclusion Outcome) : Except Resp2.Exclusion Unit :=
  value.map fun _ => ()

private def runCalls (s : ClockedSession.Server) (clients : List ClientLog) (ids : List Nat) :=
  runWire Limits.default s clients (supplied clients (ids.map ClockedSession.Event.call))

private def retained (s : ClockedSession.Server) (db : Nat) (k : Key) :=
  (s.database db).bind (·.entries k)

private def signal (db : Nat) (k : Key) (kind : Effects.Kind) : Effects.Effect := ⟨⟨db, k⟩, kind⟩

private def watchFrame : Bytes := ascii "*2\r\n$5\r\nWaTcH\r\n$2\r\n" ++ [0, 255] ++ ascii "\r\n"

example :
    decodeFrame Limits.default (watchFrame ++ ascii "MULTI\n") =
      .ok (.ok (.watch [0, 255] []), ascii "MULTI\n") := by cbv

example :
    decodeFrame Limits.default (ascii " watch \"\\x00\\xff\" \"\"\r\n") =
      .ok (.ok (.watch [0, 255] [[]]), []) := by cbv

example :
    (decode Limits.default [ascii "WATCH"], decode Limits.default [ascii "UNWATCH", ascii "extra"],
      decode Limits.default [ascii "UNWATCH"]) =
    (.ok (.wrongArity .watch), .ok (.wrongArity .unwatch), .ok .unwatch) := by cbv

-- A raw frame, its separately decoded argv, and all occurrence positions survive
-- EXEC. UNWATCH's outer acknowledgement and inner OK are distinct observations.
example :
    let clients := [inline 4 [(1, "WATCH k"), (2, "MULTI"), (3, "WATCH other"),
      (4, "  uNwAtch  "), (5, "GET k"), (6, "EXEC")]]
    (do
      let (log, _) ← (runCalls (server t10) clients [1, 2, 3, 4, 5, 6]).mapError Resp2.Exclusion.replay
      let entry := log[5]!
      let replies ← Resp2.clientReplies log 4
      let raw := entry.result.slots.map fun (slot : ExecutedSlot) =>
        (originFrame? (log.take 5) slot.origin).map fun (call : Invocation Frame) =>
          (call.id, call.client, call.invoked, call.returned, call.command.raw, call.command.argv)
      pure (replies, raw)) =
    .ok ([(1, ascii "+OK\r\n"), (2, ascii "+OK\r\n"),
      (3, ascii "-ERR WATCH inside MULTI is not allowed\r\n"), (4, ascii "+QUEUED\r\n"),
      (5, ascii "+QUEUED\r\n"), (6, ascii "*2\r\n+OK\r\n$4\r\nsame\r\n")],
      [some (4, 4, 8, 9, ascii "  uNwAtch  \r\n", [ascii "uNwAtch"]),
        some (5, 4, 10, 11, ascii "GET k\r\n", [ascii "GET", key])]) := by cbv

-- The rejected WATCH dirties the already watch-dirty transaction. The queued
-- UNWATCH, SELECT and write have no execution slots. The next MULTI is reusable.
example :
    let clients := [inline 0 [(1, "WATCH k"), (2, "MULTI"), (3, "UNWATCH"),
      (4, "SELECT 1"), (5, "SET never value"), (7, "WATCH"), (8, "EXEC"), (9, "MULTI"), (10, "EXEC")],
      inline 1 [(6, "SET k same")]]
    (do
      let (log, final) ← (runCalls (server t10) clients (List.range' 1 10)).mapError Resp2.Exclusion.replay
      let aborted ← Resp2.render [ascii "EXEC"] log[7]!.result
      let reused ← Resp2.render [ascii "EXEC"] log[9]!.result
      pure (aborted, reused, log[7]!.result.slots.length, log[7]!.result.effects,
        final.listeners.dirty 0, (final.server.session.connections 0).db,
        retained final.server 1 (ascii "never"))) =
    .ok (ascii "-EXECABORT Transaction discarded because of previous errors.\r\n",
      ascii "*0\r\n", 0, [], false, 0, none) := by cbv

example :
    let clients := [inline 0 [(1, "WATCH k"), (2, "EXEC"), (3, "DISCARD"),
      (4, "EXEC extra"), (6, "MULTI"), (7, "EXEC"), (8, "WATCH k"), (9, "MULTI"),
      (10, "SET ghost value"), (11, "DISCARD")], inline 1 [(5, "SET k same")]]
    (do
      let (log, final) ← (runCalls (server t10) clients (List.range' 1 11)).mapError Resp2.Exclusion.replay
      let bad ← Resp2.render [ascii "EXEC", ascii "extra"] log[3]!.result
      let reused ← Resp2.render [ascii "EXEC"] log[6]!.result
      pure (log[1]!.result.after.listeners.forClient 0, log[2]!.result.after.listeners.forClient 0,
        bad, reused, final.listeners.forClient 0, retained final.server 0 (ascii "ghost"))) =
    .ok ([⟨0, ⟨0, key⟩, false⟩], [⟨0, ⟨0, key⟩, false⟩],
      ascii "-EXECABORT Transaction discarded because of: wrong number of arguments for 'exec' command\r\n",
      ascii "*0\r\n", [], none) := by cbv

-- Same-value SET in DB1 invalidates its DB1 peer, preserving the DB0 watch.
-- Each retained slot state has the outer EXEC clock; SELECT is visible at the next slot.
example :
    let clients := [inline 0 [(1, "WATCH k"), (8, "MULTI"), (9, "EXEC")],
      inline 1 [(2, "SELECT 1"), (3, "WATCH k"), (10, "MULTI"), (11, "EXEC")],
      inline 2 [(4, "MULTI"), (5, "SELECT 1"), (6, "SET k same"), (7, "EXEC")]]
    (do
      let (log, final) ← (runCalls (server t10) clients (List.range' 1 11)).mapError Resp2.Exclusion.replay
      let db0 ← Resp2.render [ascii "EXEC"] log[8]!.result
      let db1 ← Resp2.render [ascii "EXEC"] log[10]!.result
      let slots := log[6]!.result.slots.map fun (slot : ExecutedSlot) =>
        (slot.origin.id, (slot.after.session.connections 2).db, slot.after.now.val)
      pure (db0, db1, slots, log[6]!.result.effects, retained final.server 0 key, retained final.server 1 key)) =
    .ok (ascii "*0\r\n", ascii "*-1\r\n", [(5, 1, 10), (6, 1, 10)],
      [signal 1 key .write], some live, some live) := by cbv

-- Inspection at equality observes the key. A supplied active sample includes
-- equality and leaves the record physically absent. There is no runtime
-- scheduler claim about either of these snapshots.
example :
    let clients := [inline 0 [(1, "WATCH k"), (2, "MULTI"), (3, "GET k"), (4, "EXEC"),
      (5, "WATCH k"), (6, "MULTI"), (7, "EXEC")]]
    let order := [.call 1, .call 2, .call 3, .call 4, .call 5, .sample 0 key, .call 6, .call 7]
    (do
      let (log, final) ← (runWire Limits.default (server t10 deadline) clients
        (supplied clients order)).mapError Resp2.Exclusion.replay
      let visible ← Resp2.render [ascii "EXEC"] log[3]!.result
      let expired ← Resp2.render [ascii "EXEC"] log[7]!.result
      pure (visible, retained log[3]!.result.after.server 0 key, log[5]!.result.effects,
        expired, retained final.server 0 key)) =
    .ok (ascii "*1\r\n$4\r\nsame\r\n", some deadline, [signal 0 key .activeExpiry],
      ascii "*-1\r\n", none) := by cbv

-- An inspected overdue entry remains physically present. A watcher registered
-- after expiry survives passive deletion. Its next EXEC can run an empty body.
example :
    let clients := [inline 0 [(1, "WATCH k"), (2, "WATCH k"), (3, "MULTI"), (4, "EXEC")],
      inline 1 [(5, "WATCH k"), (7, "MULTI"), (8, "EXEC")], inline 2 [(6, "GET k")]]
    let order := [.call 1, .advance t11, .call 2, .call 3, .call 4, .call 5, .call 6, .call 7, .call 8]
    (do
      let (log, final) ← (runWire Limits.default (server t10 deadline) clients
        (supplied clients order)).mapError Resp2.Exclusion.replay
      let preflight ← Resp2.render [ascii "EXEC"] log[4]!.result
      let cleared ← Resp2.render [ascii "EXEC"] log[8]!.result
      pure (preflight, retained log[4]!.result.after.server 0 key, log[6]!.result.effects,
        cleared, retained final.server 0 key)) =
    .ok (ascii "*-1\r\n", some deadline, [signal 0 key .passiveExpiry], ascii "*0\r\n", none) := by cbv

example :
    let clients := [inline 0 [(1, "WATCH k"), (2, "MULTI"), (3, "EXEC")]]
    let order := [.call 1, .sample 0 key, .call 2, .call 3]
    (do
      let (log, final) ← (runWire Limits.default (server t11 deadline) clients
        (supplied clients order)).mapError Resp2.Exclusion.replay
      let reply ← Resp2.render [ascii "EXEC"] log[3]!.result
      pure (reply, log[1]!.result.effects, retained final.server 0 key)) =
    .ok (ascii "*0\r\n", [signal 0 key .activeExpiry], none) := by cbv

-- There is no partial result after even a late sample or clock failure.
example :
    let clients := [inline 0 [(1, "SET k written")]]
    (status (runWire Limits.default (server t10) clients [.call 0, .sample 2 key]),
      status (runWire Limits.default (server t11) clients [.call 0, .advance t10])) =
    (.error (.transition 1 (.effect (.missingDatabase 2))), .error (.transition 1 .backwardsClock)) := by cbv

example :
    let log := inline 0 [(1, "WATCH k"), (2, "UNWATCH")]
    (status (runWire Limits.default (server t10) [log] [.call 1, .call 0]),
      status (runWire Limits.default (server t10) [log] [.call 0]),
      status (runWire Limits.default (server t10) [log, log] [.call 0]),
      status (runWire Limits.default (server t10) [inline 0 [(1, "WATCH k")], inline 1 [(1, "MULTI")]]
        [.call 0, .call 0])) =
    (.error .invalidOrder, .error .invalidOrder, .error .invalidFrames, .error .invalidOrder) := by cbv

example :
    (decodeFrame Limits.default (ascii "*2147483648\r\n"),
      decodeFrame Limits.default (ascii "*0\r\n"),
      decodeFrame Limits.default (ascii "*2\r\n$5\r\nWATCH\r\n$1\r\n"),
      decodeFrame ⟨5⟩ (ascii "*2\r\n$5\r\nWATCH\r\n$6\r\nabcdef\r\n"),
      decodeFrame ⟨5⟩ (ascii "WATCH abcdef\n"),
      decodeFrame Limits.default (ascii "\r\n")) =
    (.error .invalid, .error .invalid, .error .incomplete, .error .invalid,
      .ok (.error .watchBounds, []), .ok (.error (.transaction .emptyArgv), [])) := by cbv

example :
    let missing := client 0 [(1, ascii "WATCH")]
    let trailing := { (inline 0 [(1, "WATCH k")]) with bytes := ascii "WATCH k\r\nPING\r\n" }
    let outOfOrder := { (inline 0 [(1, "WATCH k"), (2, "UNWATCH")]) with slots :=
      [⟨1, 2, 11⟩, ⟨2, 4, 9⟩] }
    (status (runWire Limits.default (server t10) [missing] [.call 0]),
      status (runWire Limits.default (server t10) [trailing] [.call 0]),
      status (runWire Limits.default (server t10) [outOfOrder] [.call 0, .call 0])) =
    (.error .invalidFrames, .error .invalidFrames, .error .invalidFrames) := by cbv

-- A command present in B4 can remain outside the watched effect profile.
-- Command-table rejection of that same name is still a modeled rejection.
example :
    (ClockedTransaction.Wire.decode Limits.default [ascii "LPOP", key],
      decode Limits.default [ascii "LPOP", key], decode Limits.default [ascii "LPOP"]) =
    (.ok (.command (.session (.session (.data (.at key (.value .lpop)))))),
      .error .outsideWatchProfile, .ok (.transaction (.rejected (.dataWrongArity (ascii "LPOP"))))) := by cbv

example :
    let clients := [inline 0 [(1, "WATCH k")]]
    (checkedStatus (Resp2.checkWire Limits.default (server t10) clients [.call 0] [(0, [(1, ascii "+QUEUED\r\n")])]),
      checkedStatus (Resp2.checkWire Limits.default (server t10) clients [.call 0] [])) =
    (.error .differentReplies, .error .differentReplies) := by cbv

end Silmaril.Servers.Redis.ClockedTransaction.Watch.Wire
