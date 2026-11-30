module

import Lean.Data.Json.FromToJson
import Silmaril.Servers.Redis.Data.Lcs.Defs
meta import Silmaril.Servers.Redis.Data.Lcs.Defs

open Lean (Json toJson)
open Silmaril.Servers.Redis (Bytes Key)
open Silmaril.Servers.Redis.Data (Store Value)
open Silmaril.Servers.Redis.Data.Lcs

private def bytes (text : String) : Bytes := text.toUTF8.data.toList
private def jsonBytes (value : Bytes) : Json := toJson (value.map UInt8.toNat)

private def jsonBulk (value : Bytes) : Json := Json.mkObj [("bulk", jsonBytes value)]

private def jsonRange (range : Range) : Json := toJson [range.first, range.last]

private def jsonMatch (span : Match) : Json :=
  toJson ([jsonRange span.left, jsonRange span.right] ++ (span.length.toList.map toJson))

private def jsonResponse : Response → Json
  | .ok (.bulk value) => jsonBulk value
  | .ok (.integer value) => toJson value
  | .ok (.index spans length) =>
    toJson [jsonBulk (bytes "matches"), toJson (spans.map jsonMatch),
      jsonBulk (bytes "len"), toJson length]
  | .error reason => Json.mkObj [("error", .str (message reason))]
where
  message : Error → String
    | .nonStringKey => "ERR The specified keys must contain string values"
    | .invalidMinMatchLen => "ERR value is not an integer or out of range"
    | .stringTooLong => "ERR String too long for LCS"
    | .workspaceSizeOverflow => "ERR Insufficient memory, failed allocating transient memory for LCS"
    | .workspaceExceedsLimit =>
      "ERR Insufficient memory, transient memory for LCS exceeds proto-max-bulk-len"

private def argv : Command → List Bytes
  | .base a b => [bytes "LCS", a, b]
  | .len a b => [bytes "LCS", a, b, bytes "LEN"]
  | .idx a b minimum withMatchLen =>
    [bytes "LCS", a, b, bytes "IDX"] ++
      (if withMatchLen then [bytes "WITHMATCHLEN"] else []) ++
      (minimum.toList.flatMap fun n => [bytes "MINMATCHLEN", bytes (toString n)])

private def jsonValue : Option Value → Json
  | none => .null
  | some (.string value) => Json.mkObj [("string", jsonBytes value)]
  | some (.list head tail) => Json.mkObj [("list", toJson ((head :: tail).map jsonBytes))]
  | some value => Json.mkObj [("unexpectedValue", .str (reprStr value))]

private def left : Key := [0, 255]
private def right : Key := [255, 0]
private def other : Key := [0, 0]
private def missing : Key := [0]
private def config : Config := ⟨⟨1024 * 1024⟩, by unfold Silmaril.Servers.Redis.Data.Limits.Valid; decide⟩

private def emit (args : List Bytes) (reply : Json) (store : Store) : IO Unit :=
  IO.println <| (Json.mkObj [
    ("argv", toJson (args.map jsonBytes)),
    ("reply", reply),
    ("store", toJson ([left, right, other, missing].map fun key =>
      Json.mkObj [("key", jsonBytes key), ("value", jsonValue (store key))]))
  ]).compress

private inductive Action where
  | set (key : Key) (value : Bytes)
  | list (key : Key) (value : Bytes)
  | lcs (command : Command)

private def forms (a b : Key) : List Action :=
  [.lcs (.base a b), .lcs (.len a b), .lcs (.idx a b none false), .lcs (.idx a b none true),
    .lcs (.idx a b (some 2) false), .lcs (.idx a b (some 2) true)]

private def actions : List Action :=
  forms left right ++
  [.list other [0, 255]] ++ forms missing other ++ forms other missing ++
  [.lcs (.idx missing other (some (2 ^ 63)) true),
    .set left (bytes "ohmytext"), .set right (bytes "mynewtext")] ++ forms left right ++
  ([(-2 : Int), -(2 ^ 63), 0, 1, 3, 5, 2 ^ 63 - 1, 2 ^ 63, -(2 ^ 63) - 1].flatMap fun n =>
    [.lcs (.idx left right (some n) false), .lcs (.idx left right (some n) true)]) ++
  forms left missing ++ forms left left ++
  [.set left [0, 255, 97, 13, 10], .set right [0, 255, 98, 13, 10]] ++ forms left right ++
  [.set left (bytes "ab"), .set right (bytes "ba")] ++ forms left right ++ forms right left ++
  [.set left (bytes "aba"), .set right (bytes "aab")] ++ forms left right ++
  [.set left (bytes "1234"), .set right (bytes "13")] ++ forms left right ++
  [.set left []] ++ forms left right ++
  [.set left (List.replicate 511 65), .set right (List.replicate 511 66)] ++ forms left right ++
  [.set right (List.replicate 512 66)] ++ forms left right

public def main : IO Unit := do
  let mut store := Store.empty
  for action in actions do
    match action with
    | .set key value =>
      store := store.setString key value
      emit [bytes "SET", key, value] (.str "OK") store
    | .list key value =>
      store := store.write key (some (.list value []))
      emit [bytes "LPUSH", key, value] (toJson (1 : Nat)) store
    | .lcs command =>
      let (response, next) := step config store command
      store := next
      emit (argv command) (jsonResponse response) store
