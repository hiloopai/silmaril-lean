module

import Lean.Data.Json.FromToJson
import Silmaril.Servers.Redis.Data.PackedBitfields.Defs
meta import Silmaril.Servers.Redis.Data.PackedBitfields.Defs

open Lean (Json toJson)
open Silmaril.Servers.Redis (Bytes Key)
open Silmaril.Servers.Redis.Data (Limits Reply Store Value)
open Silmaril.Servers.Redis.Data.PackedBitfields

private def bytes (text : String) : Bytes := text.toUTF8.data.toList

private structure Group where
  tokens : List String
  op : Op

private def encodingToken (enc : Encoding) : String :=
  (if enc.signed then "i" else "u") ++ toString enc.width

private def offsetToken : Offset → String
  | .bit value => toString value
  | .index value => "#" ++ toString value
  | .invalid => "#"

private def get (enc : Encoding) (offset : Offset) : Group :=
  ⟨["GET", encodingToken enc, offsetToken offset], .get (some enc) offset⟩

private def set (enc : Encoding) (offset : Offset) (value : Int) : Group :=
  ⟨["SET", encodingToken enc, offsetToken offset, toString value],
    .set (some enc) offset (some value)⟩

private def incr (enc : Encoding) (offset : Offset) (value : Int) : Group :=
  ⟨["INCRBY", encodingToken enc, offsetToken offset, toString value],
    .incrby (some enc) offset (some value)⟩

private def overflow (mode : Overflow) : Group :=
  ⟨["OVERFLOW", match mode with | .wrap => "WRAP" | .sat => "SAT" | .fail => "FAIL"],
    .overflow (some mode)⟩

private def limits : Limits := ⟨1048576⟩

private structure Case where
  argv : List Bytes
  run : Store → Json × Store

private def jsonBytes (value : Bytes) : Json := toJson (value.map UInt8.toNat)

private def jsonReply : Reply → Json
  | .ok => .str "OK"
  | .null => .null
  | .nullArray => Json.mkObj [("nullArray", .bool true)]
  | .bulk value => Json.mkObj [("bulk", jsonBytes value)]
  | .integer value => toJson value
  | .array items => toJson (items.attach.map fun ⟨item, _⟩ => jsonReply item)

private def errorResponse (message : String) : Json := Json.mkObj [("error", .str message)]

private def jsonError : Error → Json
  | .data .wrongType => errorResponse "WRONGTYPE Operation against a key holding the wrong kind of value"
  | .data .invalidInteger => errorResponse "ERR value is not an integer or out of range"
  | .syntax => errorResponse "ERR syntax error"
  | .invalidOverflow => errorResponse "ERR Invalid OVERFLOW type specified"
  | .invalidEncoding => errorResponse
      "ERR Invalid bitfield type. Use something like i16 u8. Note that u64 is not supported but i64 is."
  | .invalidOffset => errorResponse "ERR bit offset is not an integer or out of range"
  | .readOnly => errorResponse "ERR BITFIELD_RO only supports the GET subcommand"
  | .data reason => errorResponse s!"unexpected packed bitfield fixture error: {repr reason}"

private def packed (readOnly : Bool) (key : Key) (groups : List Group) : Case :=
  let name := if readOnly then "BITFIELD_RO" else "BITFIELD"
  let ops := groups.map (·.op)
  let command := if readOnly then Command.bitfieldRo key ops else Command.bitfield key ops
  ⟨bytes name :: key :: (groups.flatMap (·.tokens)).map bytes, fun store =>
    let (response, next) := step limits store command
    (match response with
      | .error err => jsonError err
      | .ok reply => jsonReply reply, next)⟩

private def bf := packed false
private def ro := packed true

private def data (argv : List Bytes) (command : Silmaril.Servers.Redis.Data.Command) : Case :=
  ⟨argv, fun store =>
    let (response, next) := Silmaril.Servers.Redis.Data.step limits store command
    (match response with
      | .ok reply => jsonReply reply
      | .error err => errorResponse s!"unexpected setup error: {repr err}", next)⟩

private def k : Key := [0, 255]
private def missing := bytes "missing"
private def empty := bytes "empty"
private def listKey := bytes "list"
private def boundary := bytes "bulk-boundary"
private def u (width : Nat) : Encoding := ⟨false, width⟩
private def i (width : Nat) : Encoding := ⟨true, width⟩
private def minInt : Int := -(2 ^ 63)
private def maxInt : Int := 2 ^ 63 - 1

private def focused : List Case :=
  [bf missing [], ro missing [],
   bf missing [overflow .fail, overflow .sat],
   ro missing [overflow .fail, get (u 4) (.index 9), overflow .sat],
   ro missing [get (i 64) (.bit 7), get (u 63) (.bit 63)],
   bf missing [set (u 1) (.bit 80) 1, ⟨["GET", "U1", "0"], .get none (.bit 0)⟩],
   bf missing [set (u 1) (.bit 80) 1, get (u 64) (.bit 0)],
   bf missing [set (u 1) (.bit 80) 1, incr (u 2) (.bit 0) (maxInt + 1)],
   bf missing [set (u 1) (.bit 80) 1, get (u 2) (.bit (-1))],
   bf missing [set (u 1) (.bit 80) 1, ⟨["OVERFLOW", "unknown"], .overflow none⟩],
   bf missing [set (u 1) (.bit 80) 1, ⟨["GET", "u2"], .syntaxError⟩],
   ro missing [set (u 1) (.bit 80) 1, get (i 65) (.bit 0)],
   ro missing [set (u 1) (.bit 80) 1],
   ro missing [⟨["SET", "u1", "0", "01"], .set (some (u 1)) (.bit 0) none⟩],
   bf missing [get (u 0) (.bit (-1))],
   ro missing [get (u 1) .invalid, get (u 0) (.bit 0)],
   ro missing [get (i 64) (.index (2 ^ 57))],
   ro missing [get (u 4) (.bit (maxInt + 1))],
   ro missing [get (u 4) (.bit 8388608)],
   ro missing [get (i 64) (.bit 8388607)],
   bf missing [overflow .fail, set (u 1) (.bit 63) 2, get (u 8) (.bit 56)],
   bf missing [overflow .fail, set (u 1) (.bit 0) 2, incr (u 1) (.bit 0) (-1),
     get (u 1) (.bit 0), overflow .sat, incr (u 1) (.bit 0) 99, get (u 1) (.bit 0)],
   bf missing [incr (u 1) (.bit 0) 1, get (u 1) (.bit 0)],
   data [bytes "SET", empty, []] (.set empty []),
   ro empty [get (u 9) (.bit 7)],
   bf empty [overflow .fail, incr (u 3) (.index 10) (-1)],
   bf empty [set (u 1) (.bit 123) 1, ⟨["SET", "u1", "0", "foo"], .set (some (u 1)) (.bit 0) none⟩],
   data [bytes "LPUSH", listKey, bytes "value"] (.lpush listKey (bytes "value") []),
   ro listKey [],
   bf listKey [overflow .sat],
   bf listKey [set (u 2) (.bit 0) 2],
   bf listKey [get (i 0) (.bit 0)],
   ro listKey [incr (u 2) (.bit 0) 2],
   bf k [set (u 5) (.bit 7) 23, get (u 8) (.bit 0), get (u 8) (.index 1),
     get (i 5) (.bit 7), get (u 5) (.bit 7), get (u 1) (.bit 12)],
   bf k [set (i 5) (.index 5) (-7), get (i 5) (.bit 25), get (u 5) (.bit 25),
     get (u 5) (.bit 7)],
   bf k [overflow .sat, set (u 8) (.bit 0) (-1), get (u 8) (.bit 0),
     incr (u 8) (.bit 0) minInt, get (u 8) (.bit 0)],
   bf k [overflow .sat, set (i 8) (.bit 0) minInt, get (i 8) (.bit 0),
     set (i 8) (.bit 0) (minInt + 127), get (i 8) (.bit 0),
     set (i 8) (.bit 0) (minInt + 128), get (i 8) (.bit 0)],
   bf k [overflow .fail, set (i 8) (.bit 0) minInt, get (i 8) (.bit 0),
     overflow .wrap, set (i 8) (.bit 0) minInt, get (i 8) (.bit 0)],
   bf k [⟨["oVeRfLoW", "sAt"], .overflow (some .sat)⟩,
     ⟨["sEt", "u8", "#1", "1000"], .set (some (u 8)) (.index 1) (some 1000)⟩],
   ro k [get (u 8) (.bit 8), get (u 12) (.bit 29), get (u 9) (.bit 90)]]

private def widthCases (enc : Encoding) : List Case :=
  let low := enc.lower
  let high := low + enc.span - 1
  let offset := Offset.bit (enc.width % 8)
  [bf k [set enc offset high, incr enc offset 1, get enc offset, incr enc offset (-1),
      get enc offset],
   bf k [overflow .sat, incr enc offset maxInt, get enc offset,
      incr enc offset minInt, get enc offset],
   bf k [set enc offset low, overflow .fail, incr enc offset (-1), get enc offset,
      set enc offset high, incr enc offset 1, get enc offset],
   ro k [get enc offset, get enc (.index 3)]]

private def fixture : List Case :=
  focused ++ ((List.range 64).drop 1).flatMap (fun w => widthCases (u w)) ++
  ((List.range 65).drop 1).flatMap (fun w => widthCases (i w)) ++
  [bf boundary [set (u 2) (.bit 8388607) 3, get (u 2) (.bit 8388607)]]

private def jsonValue : Option Value → Json
  | none => .null
  | some (.string value) => Json.mkObj [("string", jsonBytes value)]
  | some (.list head tail) => Json.mkObj [("list", toJson ((head :: tail).map jsonBytes))]
  | some (.hash _) => .str "unexpected hash in packed bitfield fixture"

public def main : IO Unit := do
  let mut store := Store.empty
  for entry in fixture do
    let (reply, next) := entry.run store
    store := next
    let keys := [k, missing, empty, listKey, boundary]
    let observed := keys.map fun key =>
      Json.mkObj [("key", jsonBytes key), ("value", jsonValue (store key))]
    IO.println (Json.mkObj [("argv", toJson (entry.argv.map jsonBytes)),
      ("reply", reply), ("store", toJson observed)]).compress
