module

import Lean.Data.Json.FromToJson
import Silmaril.Servers.Redis.WireExec.Streams.Checks
meta import Silmaril.Servers.Redis.WireExec.Streams.Checks

open Lean (Json toJson)
open Silmaril.Servers.Redis (Bytes)
open Silmaril.Servers.Redis.Data (Reply Response Value)
open Silmaril.Servers.Redis.WireExec.Streams

private def octets (bytes : Bytes) : Json := toJson (bytes.map UInt8.toNat)
private def bulk (bytes : Bytes) : Json := Json.mkObj [("bulk", octets bytes)]
private def errorJson (message : String) : Json := Json.mkObj [("error", .str message)]

private def replyJson : Reply → Except String Json
  | .null => .ok .null
  | .nullArray => .ok (Json.mkObj [("nullArray", .bool true)])
  | .integer value => .ok (toJson value)
  | .bulk bytes => .ok (bulk bytes)
  | .array replies => do return toJson (← replies.mapM replyJson)
  | reply => .error s!"unexpected fixture reply {repr reply}"

private def responseJson : Response → Except String Json
  | .ok reply => replyJson reply
  | .error .wrongType =>
    .ok (errorJson "WRONGTYPE Operation against a key holding the wrong kind of value")
  | .error .streamZeroID => .ok (errorJson "ERR The ID specified in XADD must be greater than 0-0")
  | .error .streamIDNotIncreasing =>
    .ok (errorJson "ERR The ID specified in XADD is equal or smaller than the target stream top item")
  | .error .streamIDExhausted =>
    .ok (errorJson "ERR The stream has exhausted the last possible ID, unable to add more items")
  | .error error => .error s!"unexpected fixture error {repr error}"

private def valueJson : Option Value → Except String Json
  | none => .ok .null
  | some (.string bytes) => .ok (Json.mkObj [("string", octets bytes)])
  | some (.memberSet value) => .ok (Json.mkObj [("set", toJson (value.members.map octets))])
  | some (.sortedSet value) =>
    .ok (Json.mkObj [("sortedSet", toJson (value.entries.map fun entry =>
      [bulk entry.member, Json.mkObj [("binary64", toJson entry.score.bits.toNat)]]))])
  | some (.stream stream) => .ok (Json.mkObj [
      ("stream", toJson (stream.entries.map fun entry =>
        (entry.id.token, entry.fields.map fun (field, value) => (octets field, octets value)))),
      ("lastGenerated", .str stream.lastGenerated.token)])
  | some _ => .error "unexpected fixture value type"

private def storeJson (rows : List (Bytes × Option Value)) : Except String Json := do
  return toJson (← rows.mapM fun (key, value) => do return [octets key, ← valueJson value])

private def frames (bytes : Bytes) (replies : List Json) : Json :=
  Json.mkObj [("bytes", octets bytes), ("replies", toJson replies)]

private def outcome (inline chooseB : Bool) : Except String Json := do
  let replies ← (probeOperations inline chooseB).mapM (fun (_, reply) => responseJson reply)
  return Json.mkObj [("replies", toJson replies), ("store", ← storeJson (probeStore chooseB))]

private def fixture (inline : Bool) : Except String Json := do
  let (multi, exec, observe) := probeControls inline
  let (before, after) := probeObservers
  let calls := probeOperations inline false
  let requests := calls.flatMap Prod.fst
  let boundary ← (probeBoundaries inline).mapM fun (bytes, first) => do
    let observed ← match first with
      | .error message => .ok (errorJson message)
      | .ok reply => replyJson reply
    return frames bytes [observed, ← responseJson before]
  let rejected ← (probeRejectedExec inline).mapM fun (bytes, reply) => do
    return frames bytes [.str "OK", .str "QUEUED", ← replyJson reply, ← responseJson before]
  let genCalls := probeGeneratedOperations inline
  let genRequests := genCalls.flatMap Prod.fst
  let genReplies ← genCalls.mapM (fun (_, reply) => responseJson reply)
  return Json.mkObj [
    ("encoding", .str (if inline then "inline" else "multibulk")),
    ("plain", octets requests),
    ("queue", frames (multi ++ requests) (.str "OK" :: calls.map (fun _ => .str "QUEUED"))),
    ("exec", octets exec),
    ("before", frames observe [← responseJson before]),
    ("after", frames observe [← responseJson after]),
    ("initial", ← storeJson probeInitial),
    ("outcomes", toJson [← outcome inline false, ← outcome inline true]),
    ("boundary", toJson boundary),
    ("rejected_exec", toJson rejected),
    ("generated", Json.mkObj [
      ("plain", octets genRequests),
      ("replies", toJson genReplies),
      ("stores", toJson [← storeJson (probeGeneratedStore false),
                         ← storeJson (probeGeneratedStore true)])])]

public def main : IO Unit := do
  for inline in [false, true] do
    match fixture inline with
    | .ok json => IO.println json.compress
    | .error reason => throw (IO.userError reason)
