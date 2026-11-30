module

import Lean.Data.Json.FromToJson
import Silmaril.Servers.Redis.Data.Lists.Defs
meta import Silmaril.Servers.Redis.Data.Lists.Defs

open Lean (Json toJson)
open Silmaril.Servers.Redis (Bytes Key)
open Silmaril.Servers.Redis.Data
open Silmaril.Servers.Redis.Data.Lists (Request Side Placement PositionOption MoveOrder MoveCount)

private def bytes (text : String) : Bytes := text.toUTF8.data.toList
private def number (value : Int) : Bytes := bytes (toString value)

private def sideArg : Side → Bytes
  | .left => bytes "LEFT"
  | .right => bytes "RIGHT"

private def placementArg : Placement → Bytes
  | .before => bytes "BEFORE"
  | .after => bytes "AFTER"

private def positionArgs : PositionOption → List Bytes
  | .rank value => [bytes "RANK", number value]
  | .count value => [bytes "COUNT", number value]
  | .maxLen value => [bytes "MAXLEN", number value]

private def orderArg : MoveOrder → Bytes
  | .oneByOne => bytes "OBO"
  | .bulk => bytes "BULK"

private def moveArgs : MoveCount → List Bytes
  | .upTo count order => [bytes "COUNT", number count, orderArg order]
  | .exactly count order => [bytes "EXACTLY", number count, orderArg order]

private def countArgs (count : Option Int) : List Bytes :=
  count.elim [] (fun n => [bytes "COUNT", number n])

private def listArgv : Lists.Command → List Bytes
  | .llen key => [bytes "LLEN", key]
  | .lindex key i => [bytes "LINDEX", key, number i]
  | .lrange key start stop => [bytes "LRANGE", key, number start, number stop]
  | .lset key i value => [bytes "LSET", key, number i, value]
  | .linsert key placement pivot value => [bytes "LINSERT", key, placementArg placement, pivot, value]
  | .lpos key value options => [bytes "LPOS", key, value] ++ options.flatMap positionArgs
  | .lrem key count value => [bytes "LREM", key, number count, value]
  | .ltrim key start stop => [bytes "LTRIM", key, number start, number stop]
  | .lpushx key value more => bytes "LPUSHX" :: key :: value :: more
  | .rpush key value more => bytes "RPUSH" :: key :: value :: more
  | .rpushx key value more => bytes "RPUSHX" :: key :: value :: more
  | .lpop key count => [bytes "LPOP", key, number count]
  | .rpop key count => [bytes "RPOP", key] ++ count.toList.map number
  | .lmove src dst fromSide toSide => [bytes "LMOVE", src, dst, sideArg fromSide, sideArg toSide]
  | .rpoplpush src dst => [bytes "RPOPLPUSH", src, dst]
  | .lmpop key more side count =>
    [bytes "LMPOP", number (more.length + 1), key] ++ more ++ [sideArg side] ++ countArgs count
  | .lmovem src dst fromSide toSide count =>
    [bytes "LMOVEM", src, dst, sideArg fromSide, sideArg toSide] ++ count.elim [] moveArgs

private def jsonBytes (value : Bytes) : Json := toJson (value.map UInt8.toNat)

private def jsonReply : Reply → Json
  | .ok => .str "OK"
  | .null => .null
  | .nullArray => Json.mkObj [("nullArray", .bool true)]
  | .bulk value => Json.mkObj [("bulk", jsonBytes value)]
  | .integer value => toJson value
  | .array items => toJson (items.attach.map fun ⟨item, _⟩ => jsonReply item)

private def jsonError : Error → String
  | .wrongType => "WRONGTYPE Operation against a key holding the wrong kind of value"
  | .invalidInteger => "ERR value is not an integer or out of range"
  | .noSuchKey => "ERR no such key"
  | .indexOutOfRange => "ERR index out of range"
  | .signedMagnitudeOutOfRange =>
    "ERR value is out of range, value must between -9223372036854775807 and 9223372036854775807"
  | .nonnegativeRequired => "ERR value is out of range, must be positive"
  | .positiveCountRequired => "ERR count should be greater than 0"
  | .zeroRank => "ERR RANK can't be zero: use 1 to start from the first match, " ++
      "2 from the second ... or use negative to start from the end of the list"
  | .invalidPositionCount => "ERR COUNT can't be negative"
  | .invalidMaxLen => "ERR MAXLEN can't be negative"
  | reason => s!"unexpected list fixture error: {repr reason}"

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

private def a : Key := [0, 255]
private def b : Key := []
private def c : Key := [97]
private def missing : Key := [98]
private def first : Bytes := bytes "1"
private def padded : Bytes := bytes "01"
private def binary : Bytes := [0, 255, 13, 10]
private def minInt : Int := -9223372036854775808
private def maxInt : Int := 9223372036854775807

private def listCases : List Lists.Command :=
  [.llen a, .llen b, .lindex a (maxInt + 1), .lindex b (maxInt + 1),
   .lrange a 0 (-1), .lrange b (minInt - 1) 0, .lrange b 0 1,
   .lset a (maxInt + 1) [], .lset b (maxInt + 1) [],
   .linsert a .before first [], .linsert b .before first [],
   .lpos a first [], .lpos a first [.count 0], .lpos b first [],
   .lpos b first [.rank 0, .rank 1], .lpos b first [.rank minInt],
   .lpos b first [.rank (minInt - 1)], .lpos b first [.count (maxInt + 1)],
   .lpos a first [.maxLen (-1)], .lrem a minInt first, .lrem b (minInt - 1) first,
   .lrem b 0 first, .lrem a 0 first, .ltrim a 0 (-1), .ltrim b 0 (maxInt + 1),
   .ltrim b 0 1, .lpushx a [] [binary], .rpushx a [] [binary],
   .lpushx b [] [], .rpushx b [] [], .rpush b [] [],
   .lpop a 0, .lpop b 0, .lpop b (-1), .lpop a (maxInt + 1),
   .rpop a none, .rpop a (some 0), .rpop b none, .rpop b (some (-1)),
   .rpush a first [padded, first, binary, first, []], .llen a,
   .lindex a (-1), .lindex a (-6), .lindex a (-7), .lindex a minInt, .lindex a maxInt,
   .lindex a (maxInt + 1), .lrange a minInt maxInt, .lrange a (-99) (-99),
   .lrange a (-99) 0, .lrange a 3 2, .lrange a maxInt maxInt,
   .lset a minInt first, .lset a maxInt first, .lset a (maxInt + 1) first,
   .lset a (-1) binary, .linsert a .before first [], .linsert a .after first padded,
   .linsert a .after [7] [], .lpos a first [],
   .lpos a padded [.count 0], .lpos a first [.rank 2, .count 0],
   .lpos a first [.rank (-2), .count 0, .maxLen maxInt],
   .lpos a first [.count 2, .maxLen 4, .rank (-1)],
   .lpos a first [.maxLen 2, .maxLen 0, .rank 1, .rank (-1), .count 1, .count 0],
   .lpos a first [.rank maxInt], .lpos a [7] [.count 0],
   .lrem a (-1) first, .lrem a 1 first, .lrem a 0 padded, .lrem a maxInt [7],
   .lpushx a [] [binary, first], .rpushx a padded [binary, first],
   .lpop a 0, .rpop a (some 0), .lpop a 2, .rpop a (some 2),
   .ltrim a 1 (-2), .ltrim a 0 (-100), .llen a,
   .rpush a first [padded, binary], .lpop a maxInt, .llen a,
   .rpush a [] [[]], .lrem a 0 [], .llen a,
   .rpush a first [padded, binary], .rpop a (some maxInt), .llen a,
   .lmove a b .left .right, .lmove b a .right .left, .rpoplpush a b,
   .rpush a first [padded, binary], .lmove a b .left .left, .rpoplpush a b,
   .lmove a a .left .left, .lmove a a .right .right, .lmove a a .left .right,
   .lmove a a .right .left, .rpoplpush a a, .rpoplpush a c,
   .lmove a c .left .right, .lmove a c .right .right, .llen a,
   .rpush a first [binary, []], .lmpop missing [b, a] .left none,
   .lmpop missing [a, b, a] .right (some 2), .lmpop a [a, c] .left none,
   .lmpop a [c, c] .right (some maxInt), .lmpop a [c] .right none,
   .lmpop a [b] .left (some 0), .lmpop a [b] .right (some (maxInt + 1)),
   .lmovem a b .left .right none, .lmovem b a .left .right none,
   .lmovem a b .left .right (some (.upTo 0 .bulk)),
   .lmovem a b .left .right (some (.exactly (maxInt + 1) .oneByOne)),
   .rpush a first [padded, binary, []],
   .lmovem a b .left .right (some (.exactly 5 .bulk)),
   .lmovem a b .left .right (some (.exactly 4 .bulk)),
   .lmovem a a .left .left (some (.upTo 2 .oneByOne)),
   .lmovem a c .left .left (some (.upTo 2 .oneByOne)),
   .lmovem a c .right .right (some (.exactly 2 .bulk)),
   .lmovem c a .right .right (some (.upTo 2 .oneByOne)),
   .lmovem c a .left .left (some (.upTo 2 .bulk)),
   .lmovem a a .right .left (some (.upTo 2 .bulk)),
   .lmovem a a .left .right (some (.upTo 2 .oneByOne)),
   .lmovem a c .right .left (some (.upTo maxInt .bulk)), .llen a,
   .lmovem c a .left .right none, .rpop a none, .llen a]

private def cases : List (List Bytes × Request) :=
  [([bytes "SET", b, binary], .inl (.set b binary)),
   ([bytes "LPUSH", c, binary], .inl (.lpush c binary [])),
   ([bytes "LPOP", c], .inl (.lpop c))] ++
    listCases.map (fun command => (listArgv command, .inr command))

public def main : IO Unit := do
  let mut store := Store.empty
  for (argv, request) in cases do
    let (reply, next) := Lists.step Limits.default store request
    store := next
    IO.println <| (Json.mkObj [
      ("argv", toJson (argv.map jsonBytes)),
      ("reply", jsonResponse reply),
      ("store", toJson ([a, b, c, missing].map fun key =>
        Json.mkObj [("key", jsonBytes key), ("value", jsonValue (store key))]))
    ]).compress
