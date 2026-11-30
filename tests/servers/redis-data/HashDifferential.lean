module

import Lean.Data.Json.FromToJson
import Silmaril.Servers.Redis.Data.Hash.Defs
meta import Silmaril.Servers.Redis.Data.Hash.Defs
import Silmaril.Servers.Redis.Data.Lists.Defs
meta import Silmaril.Servers.Redis.Data.Lists.Defs

open Lean (Json toJson)
open Silmaril.Servers.Redis (Bytes Key)
open Silmaril.Servers.Redis.Data (Error Limits Reply Store Value)
open Silmaril.Servers.Redis.Data.Hash

private def bytes (text : String) : Bytes := text.toUTF8.data.toList

private def argv : Command → List Bytes
  | .hset k (f, v) more => [bytes "HSET", k, f, v] ++ more.flatMap fun (f, v) => [f, v]
  | .hmset k (f, v) more => [bytes "HMSET", k, f, v] ++ more.flatMap fun (f, v) => [f, v]
  | .hsetnx k f v => [bytes "HSETNX", k, f, v]
  | .hget k f => [bytes "HGET", k, f]
  | .hmget k f more => bytes "HMGET" :: k :: f :: more
  | .hexists k f => [bytes "HEXISTS", k, f]
  | .hdel k f more => bytes "HDEL" :: k :: f :: more
  | .hlen k => [bytes "HLEN", k]
  | .hstrlen k f => [bytes "HSTRLEN", k, f]
  | .hgetall k => [bytes "HGETALL", k]
  | .hkeys k => [bytes "HKEYS", k]
  | .hvals k => [bytes "HVALS", k]
  | .hincrby k f n => [bytes "HINCRBY", k, f, n]
  | .hrandfield k => [bytes "HRANDFIELD", k]
  | .hrandfieldCount k n withValues =>
    [bytes "HRANDFIELD", k, n] ++ if withValues then [bytes "WITHVALUES"] else []

private def jsonBytes (value : Bytes) : Json := toJson (value.map UInt8.toNat)

private def jsonFields (entries : List Field) : Json :=
  toJson (entries.map fun (field, value) => [jsonBytes field, jsonBytes value])

private def jsonReply : Reply → Json
  | .ok => .str "OK"
  | .null => .null
  | .nullArray => Json.mkObj [("nullArray", .bool true)]
  | .bulk value => Json.mkObj [("bulk", jsonBytes value)]
  | .integer value => toJson value
  | .array items => toJson (items.attach.map fun ⟨item, _⟩ => jsonReply item)

private def jsonError (error : Error) : Json := Json.mkObj [("error", .str (message error))]
where
  message : Error → String
    | .wrongType => "WRONGTYPE Operation against a key holding the wrong kind of value"
    | .invalidInteger => "ERR value is not an integer or out of range"
    | .offsetOutOfRange => "ERR offset is out of range"
    | .stringTooLarge => "ERR string exceeds maximum allowed size (proto-max-bulk-len)"
    | .hashValueNotInteger => "ERR hash value is not an integer"
    | .incrementOverflow => "ERR increment or decrement would overflow"
    | .integerOutOfRange => "ERR value is out of range"
    | .signedMagnitudeOutOfRange =>
      "ERR value is out of range, value must between -9223372036854775807 and 9223372036854775807"
    | .nonnegativeRequired => "ERR value is out of range, must be positive"
    | reason => s!"unexpected hash fixture error: {repr reason}"

private def jsonProjection : Projection → Json
  | .fields => .str "fields"
  | .values => .str "values"
  | .pairs => .str "pairs"

private def jsonSpec : Except Error ReplySpec → Json
  | .error err => Json.mkObj [("exact", jsonError err)]
  | .ok (.exact reply) => Json.mkObj [("exact", jsonReply reply)]
  | .ok (.permutation entries view) =>
    Json.mkObj [("permutation", jsonFields entries), ("view", jsonProjection view)]
  | .ok (.randomField entries) => Json.mkObj [("randomField", jsonFields entries)]
  | .ok (.sample entries count replacement view) => Json.mkObj [
      ("sample", jsonFields entries), ("count", toJson count), ("replacement", toJson replacement),
      ("view", jsonProjection view)]

private def jsonValue : Option Value → Json
  | none => .null
  | some (.string value) => Json.mkObj [("string", jsonBytes value)]
  | some (.list head tail) => Json.mkObj [("list", toJson ((head :: tail).map jsonBytes))]
  | some (.hash hash) => Json.mkObj [("hash", jsonFields hash.entries)]
  | some value => Json.mkObj [("unexpectedValue", .str (reprStr value))]

private structure Case where
  args : List Bytes
  run : Store → Except Error ReplySpec × Store
  hashForm : Bool

private def hashCase (command : Command) : Case :=
  ⟨argv command, fun store =>
    match execute store command with
    | .ok (spec, next) => (.ok spec, next)
    | .error error => (.error error, store), true⟩

private def listRequest (args : List Bytes)
    (request : Silmaril.Servers.Redis.Data.Lists.Request) : Case :=
  ⟨args, fun store =>
    let (reply, next) := Silmaril.Servers.Redis.Data.Lists.step Limits.default store request
    (reply.map ReplySpec.exact, next), false⟩

private def dataCase (args : List Bytes) (command : Silmaril.Servers.Redis.Data.Command) : Case :=
  listRequest args (.inl command)

private def listCase (args : List Bytes) (command : Silmaril.Servers.Redis.Data.Lists.Command) : Case :=
  listRequest args (.inr command)

private def k : Key := [0, 255]
private def s : Key := bytes "string"
private def l : Key := bytes "list"
private def missingKey : Key := bytes "missing"
private def a : Bytes := []
private def b : Bytes := bytes "b"
private def c : Bytes := [0, 255, 13, 10]
private def n : Bytes := bytes "n"
private def minInt : Bytes := bytes "-9223372036854775808"
private def maxInt : Bytes := bytes "9223372036854775807"

private def hashCommands : List Command :=
  [.hget k a, .hmget k a [b, a], .hexists k a, .hdel k a [a], .hlen k, .hstrlen k a,
   .hgetall k, .hkeys k, .hvals k, .hrandfield k, .hrandfieldCount k (bytes "-5") true,
   .hrandfieldCount k (bytes "0") false, .hincrby k a (bytes "+1"), .hincrby k a minInt,
   .hincrby k a (bytes "-1"), .hget k a, .hdel k a [a],
   .hsetnx k a [], .hsetnx k a [42], .hget k a, .hstrlen k a, .hexists k a,
   .hset k (b, c) [(a, c), (b, [1]), (c, c), (b, []), (bytes "123", [2]), (bytes "0123", [3])],
   .hmget k b [bytes "missing", a, c, b, bytes "123", bytes "0123"],
   .hsetnx k n (bytes "10"), .hlen k, .hstrlen k a, .hstrlen k (bytes "missing"),
   .hgetall k, .hkeys k, .hvals k, .hrandfield k,
   .hrandfieldCount k (bytes "0") true, .hrandfieldCount k (bytes "1") false,
   .hrandfieldCount k (bytes "2") false, .hrandfieldCount k (bytes "2") true,
   .hrandfieldCount k (bytes "50") false, .hrandfieldCount k maxInt false,
   .hrandfieldCount k (bytes "50") true, .hrandfieldCount k (bytes "-9") true,
   .hrandfieldCount k (bytes "-9") false, .hrandfieldCount k minInt false,
   .hrandfieldCount k minInt true, .hrandfieldCount k maxInt true,
   .hrandfieldCount k (bytes "-4611686018427387904") true,
   .hrandfieldCount k (bytes "9223372036854775808") false, .hrandfieldCount k (bytes "-0") false,
   .hrandfieldCount missingKey (bytes "4611686018427387903") true,
   .hincrby k n (bytes "-10"), .hget k n, .hincrby k n maxInt, .hincrby k n (bytes "1"),
   .hincrby k n minInt, .hget k n, .hincrby k b (bytes "1"), .hincrby k n (bytes "-0"),
   .hincrby k n (bytes "9223372036854775808"), .hincrby k n (bytes "-9223372036854775809"),
   .hincrby k n (bytes " 1"), .hincrby k n (bytes "01"), .hincrby k n [49, 0],
   .hmset k (n, bytes "01") [(n, bytes "-0"), (a, bytes "+1"), (b, bytes "9223372036854775808")],
   .hincrby k n (bytes "1"), .hincrby k a (bytes "1"), .hincrby k b (bytes "1"), .hgetall k,
   .hdel k a [a, b, bytes "missing"], .hdel k a [b], .hdel k c [n, c, n, bytes "123", bytes "0123"],
   .hgetall k, .hlen k, .hrandfield k,
   .hset k (a, []) [(b, [42]), (c, c), (b, [255]), (n, [])], .hgetall k,
   .hincrby k (bytes "new") (bytes "0"), .hget k (bytes "new")]

private def wrongTypeCommands (key : Key) : List Command :=
  [.hset key (a, []) [(b, [])], .hmset key (a, []) [(b, [])], .hsetnx key a [],
   .hget key a, .hmget key a [b], .hexists key a, .hdel key a [a, b], .hlen key, .hstrlen key a,
   .hgetall key, .hkeys key, .hvals key, .hincrby key a (bytes "1"), .hincrby key a (bytes "-0"),
   .hrandfield key, .hrandfieldCount key (bytes "0") true,
   .hrandfieldCount key (bytes "4611686018427387904") true]

private def cases : List Case :=
  hashCommands.map hashCase ++
  [dataCase [bytes "SET", s, []] (.set s []), dataCase [bytes "LPUSH", l, c] (.lpush l c []),
   dataCase [bytes "GET", k] (.get k), dataCase [bytes "MGET", k, s, k] (.mget k [s, k]),
   dataCase [bytes "LPUSH", k, c] (.lpush k c []), dataCase [bytes "LPOP", k] (.lpop k)] ++
  ((wrongTypeCommands s ++ wrongTypeCommands l).map hashCase) ++
  [listCase [bytes "LLEN", k] (.llen k),
   listCase [bytes "RPOP", k, bytes "-1"] (.rpop k (some (-1))),
   listCase [bytes "RPOP", k, bytes "0"] (.rpop k (some 0)),
   listCase [bytes "RPOP", missingKey, bytes "1"] (.rpop missingKey (some 1)),
   listCase [bytes "LREM", k, minInt, c] (.lrem k (-9223372036854775808) c),
   listCase [bytes "LMOVE", l, k, bytes "LEFT", bytes "RIGHT"] (.lmove l k .left .right),
   listCase [bytes "LMOVE", k, l, bytes "LEFT", bytes "RIGHT"] (.lmove k l .left .right),
   listCase [bytes "LMPOP", bytes "3", missingKey, k, l, bytes "LEFT"]
     (.lmpop missingKey [k, l] .left none),
   listCase [bytes "LMPOP", bytes "3", missingKey, l, k, bytes "LEFT"]
     (.lmpop missingKey [l, k] .left none),
   dataCase [bytes "SET", k, c] (.set k c), hashCase (.hlen k),
   dataCase [bytes "DEL", k] (.del k []), hashCase (.hset k (c, []) []),
   dataCase [bytes "LPUSH", l, c] (.lpush l c []),
   dataCase [bytes "MSET", k, c, l, []] (.mset k c [(l, [])]),
   dataCase [bytes "MGET", k, l, s] (.mget k [l, s]),
   listCase [bytes "LLEN", l] (.llen l), hashCase (.hget k c),
   dataCase [bytes "DEL", k, k, l] (.del k [k, l]), hashCase (.hget k c),
   hashCase (.hset k (c, []) []), dataCase [bytes "DEL", k, k] (.del k [k])]

public def main : IO Unit := do
  let mut store := Store.empty
  for check in cases do
    let (reply, next) := check.run store
    store := next
    IO.println <| (Json.mkObj [
      ("argv", toJson (check.args.map jsonBytes)), ("hashForm", toJson check.hashForm),
      ("reply", jsonSpec reply),
      ("store", toJson ([k, s, l, missingKey].map fun key =>
        Json.mkObj [("key", jsonBytes key), ("value", jsonValue (store key))]))
    ]).compress
