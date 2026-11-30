module

import Lean.Data.Json.FromToJson
import Silmaril.Servers.Redis.Data.Defs
meta import Silmaril.Servers.Redis.Data.Defs

open Lean (Json toJson)
open Silmaril.Servers.Redis.Data
open Silmaril.Servers.Redis (Bytes Key)

private def bytes (text : String) : Bytes := text.toUTF8.data.toList
private def number (value : Int) : Bytes := bytes (toString value)

private def argv : Command → List Bytes
  | .get k => [bytes "GET", k]
  | .set k v => [bytes "SET", k, v]
  | .del k ks => bytes "DEL" :: k :: ks
  | .lpush k v vs => bytes "LPUSH" :: k :: v :: vs
  | .lpop k => [bytes "LPOP", k]
  | .append k v => [bytes "APPEND", k, v]
  | .strlen k => [bytes "STRLEN", k]
  | .getrange k start stop => [bytes "GETRANGE", k, number start, number stop]
  | .setrange k offset v => [bytes "SETRANGE", k, number offset, v]
  | .mget k ks => bytes "MGET" :: k :: ks
  | .mset k v ps => bytes "MSET" :: k :: v :: ps.flatMap fun (k, v) => [k, v]

private def jsonBytes (value : Bytes) : Json := toJson (value.map UInt8.toNat)

private def jsonReply : Reply → Json
  | .ok => .str "OK"
  | .null => .null
  | .bulk value => Json.mkObj [("bulk", jsonBytes value)]
  | .integer value => toJson value
  | .array items => toJson (items.attach.map fun ⟨item, _⟩ => jsonReply item)
  | .nullArray => Json.mkObj [("nullArray", .bool true)]

private def jsonError : Error → String
  | .wrongType => "WRONGTYPE Operation against a key holding the wrong kind of value"
  | .invalidInteger => "ERR value is not an integer or out of range"
  | .offsetOutOfRange => "ERR offset is out of range"
  | .stringTooLarge => "ERR string exceeds maximum allowed size (proto-max-bulk-len)"
  | reason => s!"unexpected foundation error: {repr reason}"

private def jsonResponse : Response → Json
  | .ok reply => jsonReply reply
  | .error reason => Json.mkObj [("error", .str (jsonError reason))]

private def jsonValue : Option Value → Json
  | none => .null
  | some (.string value) => Json.mkObj [("string", jsonBytes value)]
  | some (.list head tail) => Json.mkObj [("list", toJson ((head :: tail).map jsonBytes))]
  | some (.hash hash) => Json.mkObj [("hash", toJson (hash.entries.map fun (field, value) =>
      [jsonBytes field, jsonBytes value]))]
  | some value => Json.mkObj [("unexpectedValue", .str (reprStr value))]

private def k : Key := [0, 255]
private def l : Key := []
private def other : Key := [97]
private def payload : Bytes := [0, 255, 13, 10]
private def minInt : Int := -9223372036854775808
private def maxInt : Int := 9223372036854775807
private def limits : Limits := ⟨1024 * 1024⟩

private def commands : List Command :=
  [.get k, .strlen k, .getrange k 0 (-1), .setrange k maxInt [],
   .append k [], .get k, .strlen k, .getrange k 0 (-1), .append k payload, .get k,
   .getrange k 0 (-100), .getrange k (-100) (-99), .getrange k (-99) (-100),
   .getrange k (-3) (-2), .getrange k 4 5, .getrange k minInt maxInt,
   .getrange k maxInt maxInt, .getrange k (minInt - 1) 0, .getrange k 0 (maxInt + 1),
   .setrange k 1 [42], .setrange k 6 [255], .setrange k maxInt [],
   .setrange k (maxInt + 1) [], .setrange k maxInt [1],
   .setrange k limits.maxBulkLen [1],
   .setrange other 2 [255], .del other [other],
   .lpush l [] [payload], .lpush l [55] [], .get l, .strlen l, .append l [],
   .getrange l 0 (-1), .getrange l 0 (maxInt + 1),
   .setrange l (-1) [], .setrange l maxInt [], .setrange l maxInt [1],
   .mget l [k, other, k], .lpop l, .lpop l, .lpop l, .lpop l,
   .set l [], .mget l [other, l], .lpush l [0] [], .lpop l,
   .set k (bytes "1234"), .getrange k (-3) 2, .append k (bytes "5"), .strlen k,
   .del l [l, other], .lpush l [] [], .mset l [1] [(other, payload), (l, [])],
   .mget l [other, l, k], .del l [k, other, l], .lpush l [1] [], .set l [2], .del l [],
   .lpush l [1] [], .del l [l]]

public def main : IO Unit := do
  let mut store := Store.empty
  for command in commands do
    let (reply, next) := step limits store command
    store := next
    IO.println <| (Json.mkObj [
      ("argv", toJson ((argv command).map jsonBytes)),
      ("reply", jsonResponse reply),
      ("store", toJson ([k, l, other].map fun key =>
        Json.mkObj [("key", jsonBytes key), ("value", jsonValue (store key))]))
    ]).compress
