module

import Lean.Data.Json.FromToJson
import Silmaril.Servers.Redis.WireExec.Lcs.Defs
meta import Silmaril.Servers.Redis.WireExec.Lcs.Defs

open Lean (Json toJson)
open Silmaril.Servers Silmaril.Servers.Redis
open ListArgv (ascii)
open WireHistory (Slot)
open WireHistory.Lcs (Request Response lcsStep)
open WireHistory.HyperLogLog (pfaddStep)

private def octets (bytes : Bytes) : Json := toJson (bytes.map UInt8.toNat)
private def bulk (bytes : Bytes) : Json := Json.mkObj [("bulk", octets bytes)]

private def replyJson : Data.Reply → Json
  | .null => .null
  | .ok => .str "OK"
  | .integer value => toJson value
  | .bulk value => bulk value
  | .array items => toJson (items.attach.map fun ⟨item, _⟩ => replyJson item)
  | reply => .str s!"unexpected fixture success {repr reply}"

private def responseJson : Response → Except String Json
  | .ok reply => .ok (replyJson reply)
  | .error reason => do
    let message ← match reason with
      | .inl (.inherited (.inherited .wrongType)) =>
        pure "WRONGTYPE Operation against a key holding the wrong kind of value"
      | .inl (.inherited (.inherited .invalidHyperLogLogString)) =>
        pure "WRONGTYPE Key is not a valid HyperLogLog string value."
      | .inr .nonStringKey => pure "ERR The specified keys must contain string values"
      | .inr .invalidMinMatchLen => pure "ERR value is not an integer or out of range"
      | .inr .stringTooLong => pure "ERR String too long for LCS"
      | .inr .workspaceSizeOverflow => pure "ERR Insufficient memory, failed allocating transient memory for LCS"
      | .inr .workspaceExceedsLimit => pure "ERR Insufficient memory, transient memory for LCS exceeds proto-max-bulk-len"
      | _ => throw s!"unexpected fixture error {repr reason}"
    return Json.mkObj [("error", .str message)]

private def valueJson : Option Data.Value → Except String Json
  | none => .ok .null
  | some (.string bytes) => .ok (Json.mkObj [("string", octets bytes)])
  | some (.list head tail) => .ok (Json.mkObj [("list", toJson ((head :: tail).map octets))])
  | some (.hash fields) =>
    .ok (Json.mkObj [("hash", toJson (fields.entries.map fun (key, value) => [octets key, octets value]))])
  | some (.array array) =>
    .ok (Json.mkObj [("array", toJson (array.entries.map fun (index, value) => [toJson index, octets value]))])
  | some value => .error s!"unexpected fixture value {repr value}"

private def left := ascii "left"
private def right := ascii "right"
private def missing := ascii "missing"
private def cells := ascii "cells"
private def hll : Key := [0, 255, 13, 10]
private def tie := ascii "tie"
private def other := ascii "other"

private def lcs (a b : Key) (args : List String := []) : List Bytes :=
  ascii "lCs" :: a :: b :: args.map ascii

private def lcsOptions (args : List String) := lcs left right args

private def commands : List (List Bytes) :=
  [lcs missing [], lcs missing [] ["IDX", "WITHMATCHLEN"],
   [ascii "SET", left, ascii "abXcde"], [ascii "SET", right, ascii "zabYcde"],
   lcsOptions [], lcsOptions ["leN"], lcsOptions ["iDx"], lcsOptions ["idx", "WITHMATCHLEN"],
   lcsOptions ["WITHMATCHLEN", "idx"], lcsOptions ["IDX", "MINMATCHLEN", "0"],
   lcsOptions ["MINMATCHLEN", "2", "IDX"],
   lcsOptions ["IDX", "WITHMATCHLEN", "MINMATCHLEN", "3"],
   lcsOptions ["IDX", "MINMATCHLEN", "3", "WITHMATCHLEN"],
   lcsOptions ["WITHMATCHLEN", "IDX", "MINMATCHLEN", "3"],
   lcsOptions ["WITHMATCHLEN", "MINMATCHLEN", "3", "IDX"],
   lcsOptions ["MINMATCHLEN", "3", "IDX", "WITHMATCHLEN"],
   lcsOptions ["MINMATCHLEN", "3", "WITHMATCHLEN", "IDX"],
   lcsOptions ["IDX", "MINMATCHLEN", "9223372036854775807"],
   lcsOptions ["IDX", "MINMATCHLEN", "-9223372036854775808"],
   lcsOptions ["IDX\x00tail", "MiNmAtChLeN\x00tail", "-1", "WITHMATCHLEN\x00tail"],
   lcsOptions ["LEN\x00tail"],
   [ascii "ARSET", cells, ascii "2", [255, 0]],
   lcs cells right ["IDX", "MINMATCHLEN", "+1"],
   lcs left cells ["IDX", "MINMATCHLEN", "9223372036854775808"],
   lcs cells missing,
   [ascii "PFADD", cells], [ascii "PFADD", left], [ascii "pFaDd", hll, []],
   [ascii "pFaDd", hll, []], lcs hll hll ["LEN"], [ascii "GET", hll],
   [ascii "SET", tie, ascii "ab"], [ascii "SET", other, ascii "ba"],
   lcs tie other, lcs other tie, lcs tie other ["IDX", "WITHMATCHLEN"],
   [ascii "SET", [], [0, 255, 13, 10]], lcs [] [] ["IDX", "WITHMATCHLEN"], lcs [] [],
   [ascii "SET", other, ascii "123"], lcs other missing, lcs other other] ++
  (["", "+1", "-0", "01", "-01", " 1", "1 ", "1\x00tail", "1a", "١", "9223372036854775808",
    "-9223372036854775809", "100000000000000000000"].map fun token =>
      lcsOptions ["IDX", "MINMATCHLEN", token]) ++ [lcsOptions ["IDX", "WITHMATCHLEN"]]

private def keys : List Key := ((commands.filterMap (·[1]?)) ++ [missing, []]).eraseDups

private def snapshot (store : Data.Store) : Except String Json := do
  return toJson (← keys.mapM fun key => do return [octets key, ← valueJson (store key)])

private def low : Data.Lcs.Config := ⟨⟨1048576⟩, by unfold Data.Limits.Valid; decide⟩
private def high : Data.Lcs.Config := ⟨⟨4 * 2 ^ 32⟩, by unfold Data.Limits.Valid; decide⟩
private def sparseMaxBytes : Nat := 21

/-- Interpret the deterministic subset used by the cumulative fixture. -/
private def fixtureStep (config : Data.Lcs.Config) (store : Data.Store) :
    Request → Option (Response × Data.Store)
  | .inr request => some (lcsStep config store request)
  | .inl request =>
    let result := match request with
      | .inr request => pfaddStep config.val sparseMaxBytes store request
      | .inl (.inl (.inr request)) =>
        let (reply, next) := Data.Arrays.step store request
        some (reply.mapError (WireHistory.PackedBitfields.HandlerError.inherited ∘ WireHistory.Arrays.arrayError), next)
      | .inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl request))))))) =>
        match WireHistory.stepWith config.val store request [] with
        | some (.ok (.exact reply), next) => some (.ok reply, next)
        | some (.error reason, next) => some (.error (.inherited (.inherited reason)), next)
        | _ => none
      | _ => none
    result.map fun (reply, next) => (reply.mapError Sum.inl, next)

private def line (text : String) : Bytes := ascii (text ++ "\r\n")

private def escaped (byte : UInt8) : Bytes :=
  if 0x20 ≤ byte && byte < 0x7f && byte != 0x22 && byte != 0x5c then [byte]
  else
    let hex (n : UInt8) := if n < 10 then n + 0x30 else n + 0x57
    [0x5c, 0x78, hex (byte / 16), hex (byte % 16)]

private def frame (inline : Bool) (args : List Bytes) : Bytes :=
  if inline then
    List.intercalate [0x20] (args.map fun arg => [0x22] ++ arg.flatMap escaped ++ [0x22]) ++ line ""
  else
    line s!"*{args.length}" ++ args.flatMap (fun arg => line s!"${arg.length}" ++ arg ++ line "")

private def boundaryOptions : List (String × List Bytes) :=
  [("keyless", [ascii "LCS"]), ("one-key", [ascii "LCS", left]),
   ("suffixed-name", ascii "LCS\x00tail" :: [left, right]),
   ("missing-minimum", lcsOptions ["IDX", "MINMATCHLEN"]),
   ("unknown-option", lcsOptions ["extra"]),
   ("duplicate-index", lcsOptions ["IDX", "IDX"]),
   ("duplicate-width", lcsOptions ["IDX", "WITHMATCHLEN", "WITHMATCHLEN"]),
   ("duplicate-minimum", lcsOptions ["IDX", "MINMATCHLEN", "1", "MINMATCHLEN", "2"]),
   ("ambiguous-mode", lcsOptions ["LEN", "IDX"]),
   ("no-index", lcsOptions ["WITHMATCHLEN", "MINMATCHLEN", "2"]),
   ("nonkeyword-suffix", lcsOptions ["IDXtail"])]

private def queueSlots : List Slot :=
  commands.mapIdx fun i _ => ⟨101 + 3 * i, 2 + 2 * i, 3 + 2 * i⟩

private def fixture (inline : Bool) (config : Data.Lcs.Config) : Except String Json := do
  let frames := commands.map (frame inline)
  let body := frames.flatten
  let multi := frame inline [ascii "MULTI"]
  let exec := frame inline [ascii "EXEC"]
  let multiSlot : Slot := ⟨5, 0, 1⟩
  let execSlot : Slot := ⟨9, 2 + 2 * commands.length, 3 + 2 * commands.length⟩
  let some plain := WireHistory.Lcs.decodeLog config 0 body queueSlots
    | throw "unbatched fixture rejected"
  let tx : WireExec.ClientLog := ⟨0, multi ++ body ++ exec, .transaction [] multiSlot queueSlots execSlot []⟩
  let some ⟨[], some batch, []⟩ := WireExec.Lcs.decodeClient config tx
    | throw "clean EXEC fixture rejected"
  unless plain.map Invocation.id == queueSlots.map Slot.id &&
      batch.queued.map Invocation.id == queueSlots.map Slot.id &&
      batch.fifo == plain.map Invocation.command && (batch.call 0).id == execSlot.id do
    throw "incorrect occurrence IDs or FIFO requests"
  let mut store := Data.Store.empty
  let mut steps := #[]
  let mut responses := []
  for (bytes, call) in frames.zip plain do
    let .ok (.ok request, suffix) := WireHistory.Lcs.decodeFrame config (bytes ++ exec)
      | throw "could not decode frame with suffix"
    unless request == call.command && suffix == exec do throw "incorrect command or suffix"
    let some (response, next) := fixtureStep config store call.command
      | throw s!"fixture left the deterministic handler domain at {repr call.command}"
    store := next
    responses := response :: responses
    steps := steps.push (Json.mkObj [("bytes", octets bytes), ("reply", ← responseJson response),
      ("store", ← snapshot store)])
  let recorded (items : List Response) (id : Nat) : WireExec.Lcs.FrameReply :=
    if id = multiSlot.id then .multiOK else if id = execSlot.id then .exec items else .queued
  let occurrences := batch.occurrences responses.reverse
  let slotReplies ← occurrences.mapM fun (_, op) => responseJson op.resp
  let expectedReplies ← responses.reverse.mapM responseJson
  unless (occurrences.map Prod.fst == queueSlots.map Slot.id) &&
      slotReplies == expectedReplies &&
      (WireExec.Lcs.complete config [tx] (recorded responses.reverse)).isSome &&
      (WireExec.Lcs.complete config [tx] (recorded responses.tail.reverse)).isNone do
    throw "incorrect EXEC slots or reply arity"

  let rejected ← boundaryOptions.mapM fun (label, argv) => do
    let bytes := frame inline argv
    let .ok (.error reason, rest) := WireHistory.Lcs.decodeFrame config (bytes ++ exec)
      | throw s!"admitted excluded argv: {label}"
    let selected := match reason with
      | .inr .wrongArity => label == "keyless" || label == "one-key"
      | .inr .unsupportedOptions => label != "keyless" && label != "one-key" && label != "suffixed-name"
      | .inl _ => label == "suffixed-name"
    unless selected && rest == exec do throw s!"incorrect rejection or suffix: {label}"
    let tx : WireExec.ClientLog :=
      ⟨0, multi ++ bytes ++ exec, .transaction [] multiSlot [⟨101, 2, 3⟩] ⟨9, 4, 5⟩ []⟩
    unless (WireExec.Lcs.decodeClient config tx).isNone do throw s!"admitted excluded slot: {label}"
    return Json.mkObj [("label", .str label), ("bytes", octets bytes)]

  let inlinePrefix := ascii "LCS left right LEN" ++ List.replicate
    (Wire.Inline.maxPrefixLength - (ascii "LCS left right LEN").length - 1) 0x20
  let inlineCap := inlinePrefix ++ line ""
  if inline then
    let .ok (.ok (.inr (.len a b)), rest) := WireHistory.Lcs.decodeFrame config (inlineCap ++ exec)
      | throw "inline prefix at the limit was rejected"
    unless a == left && b == right && rest == exec do throw "incorrect inline-limit result"
    let .error .invalid := WireHistory.Lcs.decodeFrame config (inlinePrefix ++ [0x20] ++ line "")
      | throw "inline prefix above the limit was accepted"

  return Json.mkObj [("encoding", .str (if inline then "inline" else "multibulk")),
    ("maxBulkLen", toJson config.val.maxBulkLen), ("steps", toJson steps), ("rejected", toJson rejected),
    ("multi", octets multi), ("exec", octets exec), ("discard", octets (frame inline [ascii "DISCARD"])),
    ("inlineCap", if inline then octets inlineCap else .null),
    ("workspaceFrames", toJson ([lcs missing left ["LEN"],
      lcs missing left ["IDX", "MINMATCHLEN", "+1"]].map (octets ∘ frame inline)))]

public def main : IO Unit := do
  for config in [low, high] do
    for inline in [false, true] do
      match fixture inline config with
      | .ok json => IO.println json.compress
      | .error reason => throw (IO.userError reason)
