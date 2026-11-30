module

import Lean.Data.Json.FromToJson
import Silmaril.Servers.Redis.Data.Hash.Counted.Defs
meta import Silmaril.Servers.Redis.Data.Hash.Counted.Defs

open Lean (Json toJson)
open Silmaril.Servers.Redis (Bytes Key)
open Silmaril.Servers.Redis.Data (Error Reply Response Store Value)
open Silmaril.Servers.Redis.Data.Hash (Field)
open Silmaril.Servers.Redis.Data.Hash.Counted

private def bytes (text : String) : Bytes := text.toUTF8.data.toList

private def fieldsBlock (count : Nat) (items : List Bytes) : List Bytes :=
  bytes "FIELDS" :: bytes (toString count) :: items

private def conditionToken : Condition → List Bytes
  | .unconditional => []
  | .fnx => [bytes "FNX"]
  | .fxx => [bytes "FXX"]

private def conditionId : Condition → String
  | .unconditional => "plain"
  | .fnx => "fnx"
  | .fxx => "fxx"

private structure Case where
  args : List Bytes
  run : Store → Response × Store
  form : Option String := none

private def counted (command : Command) (optionsAfter : Bool := false) : Case :=
  let (args, form) := match command with
    | .hgetdel key first more =>
      ([bytes "HGETDEL", key] ++ fieldsBlock (more.length + 1) (first :: more), "hgetdel")
    | .hgetex key first more =>
      ([bytes "HGETEX", key] ++ fieldsBlock (more.length + 1) (first :: more), "hgetex")
    | .hsetex key condition keepTTL first more =>
      let options := conditionToken condition ++ if keepTTL then [bytes "KEEPTTL"] else []
      let block := fieldsBlock (more.length + 1) ((first :: more).flatMap fun (f, v) => [f, v])
      let args := if optionsAfter then block ++ options.reverse else options ++ block
      (bytes "HSETEX" :: key :: args, "hsetex-" ++ conditionId condition ++
        if keepTTL then "-keepttl" else "")
  ⟨args, fun store => step store command, some form⟩

private def k : Key := [0, 255]
private def s : Key := bytes "string"
private def l : Key := bytes "list"
private def m : Key := bytes "set"
private def a : Bytes := []
private def b : Bytes := [98]
private def c : Bytes := [0, 255, 13, 10]
private def absent : Bytes := bytes "absent"
private def token : Bytes := bytes "FIELDS"

private def wrongType (key : Key) : List Case :=
  [.hgetdel key a [b], .hgetex key a [b], .hsetex key .fnx true (a, []) [],
   .hsetex key .fxx false (b, []) []].map fun command => counted command

private def cases : List Case :=
  [⟨[bytes "SET", s, c], fun store => (.ok .ok, store.setString s c), none⟩,
   ⟨[bytes "LPUSH", l, c], fun store => (.ok (.integer 1), store.write l (some (.list c []))), none⟩,
   ⟨[bytes "SADD", m, c], fun store =>
     (.ok (.integer 1), store.write m (some (.memberSet ⟨[c], by simp, by simp⟩))), none⟩,
   counted (.hgetdel k a [b, a]),
   counted (.hgetex k a [b, a]),
   counted (.hsetex k .fxx false (a, [42]) []),
   counted (.hsetex k .fnx false (a, []) [(a, c)]),
   counted (.hsetex k .unconditional false (b, c) [(b, []), (c, [42])]),
   counted (.hgetex k b [absent, a, b, c]),
   counted (.hsetex k .fnx false (absent, [1]) [(a, [7])]),
   counted (.hsetex k .fxx false (a, [7]) [(absent, [1])]),
   counted (.hsetex k .fnx true (token, [1]) [(token, bytes "FNX")]),
   counted (.hsetex k .fxx true (a, [7]) [(a, [255]), (b, [])]) true,
   counted (.hsetex k .unconditional true (a, c) [(a, [42])]),
   counted (.hsetex k .fnx true (absent, [7]) [(token, [])]) true,
   counted (.hsetex k .fxx true (a, [7]) [(absent, [])]),
   counted (.hsetex k .fxx false (a, [7]) [(a, [2])]) true,
   counted (.hgetdel k absent [absent]),
   counted (.hgetdel k token [a, token, absent, b, a]),
   counted (.hgetex k a [c, c, token]),
   counted (.hgetdel k c [c]),
   counted (.hgetex k c [a])]
  ++ wrongType s ++ wrongType l ++ wrongType m
  ++ [counted (.hsetex m .unconditional false (a, []) [])]

private def jsonBytes (value : Bytes) : Json := toJson (value.map UInt8.toNat)

private def jsonReply : Reply → Json
  | .ok => .str "OK"
  | .null => .null
  | .nullArray => Json.mkObj [("nullArray", .bool true)]
  | .bulk value => Json.mkObj [("bulk", jsonBytes value)]
  | .integer value => toJson value
  | .array items => toJson (items.attach.map fun ⟨item, _⟩ => jsonReply item)

private def jsonResponse : Response → Json
  | .ok reply => jsonReply reply
  | .error err => Json.mkObj [("error", .str (match err with
      | .wrongType => "WRONGTYPE Operation against a key holding the wrong kind of value"
      | _ => s!"unexpected counted hash fixture error: {repr err}"))]

private def jsonValue : Option Value → Json
  | none => .null
  | some (.string value) => Json.mkObj [("string", jsonBytes value)]
  | some (.list head tail) => Json.mkObj [("list", toJson ((head :: tail).map jsonBytes))]
  | some (.hash hash) =>
    Json.mkObj [("hash", toJson (hash.entries.map fun (f, v) => [jsonBytes f, jsonBytes v]))]
  | some (.memberSet set) => Json.mkObj [("set", toJson (set.members.map jsonBytes))]

public def main : IO Unit := do
  let mut store := Store.empty
  for check in cases do
    let (reply, next) := check.run store
    store := next
    IO.println <| (Json.mkObj [
      ("argv", toJson (check.args.map jsonBytes)), ("form", toJson check.form),
      ("reply", Json.mkObj [("exact", jsonResponse reply)]),
      ("store", toJson ([k, s, l, m].map fun key =>
        Json.mkObj [("key", jsonBytes key), ("value", jsonValue (store key))]))
    ]).compress
