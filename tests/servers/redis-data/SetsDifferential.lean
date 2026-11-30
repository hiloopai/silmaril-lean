module

import Lean.Data.Json.FromToJson
import Lean.Data.Json.Parser
import Silmaril.Servers.Redis.Data.Hash.Defs
import Silmaril.Servers.Redis.Data.Lists.Defs
import Silmaril.Servers.Redis.Data.Sets.Defs
meta import Silmaril.Servers.Redis.Data.Hash.Defs
meta import Silmaril.Servers.Redis.Data.Lists.Defs
meta import Silmaril.Servers.Redis.Data.Sets.Defs

open Lean (Json fromJson? toJson)
open Silmaril.Servers.Redis (Bytes Key)
open Silmaril.Servers.Redis.Data

private def bytes (text : String) : Bytes := text.toUTF8.data.toList
private def number (n : Int) : Bytes := bytes (toString n)

private def cardArgs (name : String) (key : Key) (more : List Key) (limits : List Int) :
    List Bytes :=
  bytes name :: number (more.length + 1) :: key :: more ++
    limits.flatMap fun n => [bytes "lImIt", number n]

private def setArgs : Sets.Command → List Bytes
  | .sadd k m ms => bytes "SADD" :: k :: m :: ms
  | .srem k m ms => bytes "SREM" :: k :: m :: ms
  | .scard k => [bytes "SCARD", k]
  | .sismember k m => [bytes "SISMEMBER", k, m]
  | .smismember k m ms => bytes "SMISMEMBER" :: k :: m :: ms
  | .smove k dest m => [bytes "SMOVE", k, dest, m]
  | .smembers k => [bytes "SMEMBERS", k]
  | .sdiff k ks => bytes "SDIFF" :: k :: ks
  | .sinter k ks => bytes "SINTER" :: k :: ks
  | .sunion k ks => bytes "SUNION" :: k :: ks
  | .sdiffstore dest k ks => bytes "SDIFFSTORE" :: dest :: k :: ks
  | .sinterstore dest k ks => bytes "SINTERSTORE" :: dest :: k :: ks
  | .sunionstore dest k ks => bytes "SUNIONSTORE" :: dest :: k :: ks
  | .sdiffcard k ks limits => cardArgs "SDIFFCARD" k ks limits
  | .sintercard k ks limits => cardArgs "SINTERCARD" k ks limits
  | .sunioncard k ks limits => cardArgs "SUNIONCARD" k ks limits
  | .srandmember k count => bytes "SRANDMEMBER" :: k :: (count.map number).toList
  | .spop k count => bytes "SPOP" :: k :: (count.map number).toList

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
  | .setLimitOutOfRange => "ERR LIMIT can't be negative"
  | .nonnegativeRequired => "ERR value is out of range, must be positive"
  | .signedMagnitudeOutOfRange =>
    "ERR value is out of range, value must between -9223372036854775807 and 9223372036854775807"
  | reason => s!"unexpected set fixture error: {repr reason}"

private def jsonResponse : Response → Json
  | .ok reply => jsonReply reply
  | .error reason => Json.mkObj [("error", .str (jsonError reason))]

private def jsonValue : Option Value → Json
  | none => .null
  | some (.string value) => Json.mkObj [("string", jsonBytes value)]
  | some (.list head tail) => Json.mkObj [("list", toJson ((head :: tail).map jsonBytes))]
  | some (.hash value) => Json.mkObj [("hash", toJson (value.entries.map fun (field, item) =>
      [jsonBytes field, jsonBytes item]))]
  | some (.memberSet value) => Json.mkObj [("set", toJson (value.members.map jsonBytes))]

private def a : Key := [0, 255]
private def b : Key := []
private def dest : Key := bytes "dest"
private def wrong : Key := bytes "str"
private def listKey : Key := bytes "list"
private def hashKey : Key := bytes "hash"
private def missing : Key := bytes "missing"
private def one : Bytes := bytes "1"
private def leadingZero : Bytes := bytes "01"
private def binary : Bytes := [0, 13, 10, 255]
private def lower : Int := -9223372036854775808
private def upper : Int := 9223372036854775807

private inductive Request where
  | base (args : List Bytes) (command : Command)
  | lists (args : List Bytes) (command : Lists.Command)
  | hash (args : List Bytes) (command : Hash.Command)
  | sets (command : Sets.Command)

private def Request.argv : Request → List Bytes
  | .base args _ => args
  | .lists args _ => args
  | .hash args _ => args
  | .sets command => setArgs command

private def commands : List Request :=
  [.base [bytes "SET", wrong, binary] (.set wrong binary),
   .base [bytes "LPUSH", listKey, one] (.lpush listKey one [])] ++
  ([.scard a, .sismember a one, .smismember a one [[], one], .srem a one [one],
    .smembers a, .smove a wrong one, .sadd wrong one [], .srem listKey one [],
    .scard wrong, .sismember listKey one, .smismember wrong one [one],
    .sadd a one [one], .sadd a [] [binary, leadingZero, []], .sadd a one [one, []],
    .scard a, .sismember a leadingZero, .smismember a [] [[42], binary, one, leadingZero, []],
    .smembers a, .smove a wrong [42], .smove wrong b one,
    .smove a a one, .smove a a [42], .smove a b binary, .sadd b one [[], one],
    .smove a b one, .srem a [42] [[42]], .sadd a one [binary],
    .sdiff a [b, missing], .sdiff a [a], .sdiff missing [wrong],
    .sinter a [b, a], .sinter missing [wrong], .sinter a [missing],
    .sunion a [b, missing, a], .sunion wrong [b],
    .sunionstore wrong a [listKey], .sunionstore dest a [b, missing],
    .sinterstore dest missing [wrong], .sinterstore dest a [b, a],
    .sdiffstore dest a [b], .sdiffstore dest a [a],
    .sadd dest one [], .sinterstore dest missing [a],
    .sunionstore wrong a [b], .sunionstore a a [b],
    .sdiffcard a [b] [], .sdiffcard a [b] [1], .sdiffcard a [b] [0, 1],
    .sdiffcard a [a] [0], .sdiffcard a [listKey] [-1], .sdiffcard missing [listKey] [1],
    .sintercard a [b] [], .sintercard a [b] [1], .sintercard a [b] [1, 0],
    .sintercard missing [listKey] [upper], .sintercard a [b] [upper + 1],
    .sunioncard a [b, a, missing] [], .sunioncard a [b] [1], .sunioncard a [b] [0],
    .sunioncard a [b] [upper], .sunioncard missing [listKey] [0],
    .sunioncard missing [listKey] [-1, 0],
    .srandmember a none, .srandmember a (some 1), .srandmember a (some 2),
    .srandmember a (some upper), .srandmember a (some (-7)), .srandmember a (some 0),
    .srandmember missing none, .srandmember missing (some 1),
    .srandmember missing (some (-1)), .srandmember listKey (some 0),
    .srandmember listKey (some lower), .srandmember listKey (some (lower - 1)),
    .srandmember a (some (upper + 1)),
    .spop missing none, .spop missing (some 1), .spop listKey (some 0),
    .spop listKey (some (-1)), .spop missing (some (upper + 1)),
    .spop a (some 0), .spop a (some 2), .spop a none, .spop a (some upper),
    .spop a none, .sadd dest one [], .smove dest a one, .smembers dest,
    .srem b [] [[], one, binary, binary], .scard b,
    .sadd b binary []] : List Sets.Command).map Request.sets ++
  [.hash [bytes "HSET", hashKey, one, [], [], binary] (.hset hashKey (one, []) [([], binary)]),
   .sets (.sadd hashKey one []),
   .sets (.smove b hashKey [42]),
   .lists [bytes "LPOP", missing, one] (.lpop missing 1),
   .lists [bytes "LPOP", b, one] (.lpop b 1),
   .sets (.spop missing (some 1)),
   .hash [bytes "HSET", b, one, binary] (.hset b (one, binary) []),
   .base [bytes "GET", b] (.get b),
   .base [bytes "MGET", b, listKey, hashKey, missing] (.mget b [listKey, hashKey, missing]),
   .sets (.sunionstore hashKey b [listKey]),
   .hash [bytes "HGET", hashKey, []] (.hget hashKey []),
   .sets (.sunionstore hashKey b []),
   .hash [bytes "HGET", hashKey, one] (.hget hashKey one),
   .sets (.smembers hashKey),
   .base [bytes "LPUSH", b, binary] (.lpush b binary []),
   .base [bytes "LPOP", b] (.lpop b),
   .base [bytes "DEL", b, b] (.del b [b]),
   .sets (.sadd b one []),
   .base [bytes "SET", b, one] (.set b one),
   .sets (.smembers b)]

private def keys : List Key := [a, b, dest, wrong, listKey, hashKey, missing]

private def replay (choices : List (List Bytes)) : IO Unit := do
  unless choices.length = commands.length do
    throw (IO.userError "one choice is required for each request")
  let mut store := Store.empty
  for (request, choice) in commands.zip choices do
    let result ← match request with
      | .base _ command => pure (some (step Limits.default store command))
      | .lists _ command => pure (some (Lists.step Limits.default store (.inr command)))
      | .hash _ command =>
        match Hash.execute store command with
        | .ok (.exact reply, next) => pure (some (.ok reply, next))
        | .error reason => pure (some (.error reason, store))
        | .ok _ => throw (IO.userError "mixed set fixtures require exact hash replies")
      | .sets command => pure (Sets.stepWith store command choice)
    let some (reply, next) := result
      | throw (IO.userError s!"inadmissible choice {repr choice} for {repr request.argv}")
    store := next
    IO.println <| (Json.mkObj [
      ("reply", jsonResponse reply),
      ("store", toJson (keys.map fun key =>
        Json.mkObj [("key", jsonBytes key), ("value", jsonValue (store key))]))
    ]).compress

public def main (args : List String) : IO Unit := do
  match args with
  | [] =>
    IO.println <| (Json.mkObj [
      ("keys", toJson (keys.map jsonBytes)),
      ("requests", toJson (commands.map fun request => request.argv.map jsonBytes))
    ]).compress
  | [path] =>
    let raw : Except String (List (List (List Nat))) :=
      (Json.parse (← IO.FS.readFile path)).bind fromJson?
    let .ok choices := raw
      | throw (IO.userError "invalid sample fixture")
    replay (choices.map (·.map (·.map UInt8.ofNat)))
  | _ => throw (IO.userError "expected at most one sample file")
