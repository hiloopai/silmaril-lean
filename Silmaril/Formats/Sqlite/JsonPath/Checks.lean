module

import Silmaril.Formats.Sqlite.JsonPath.Thms
import Silmaril.Formats.Sqlite.JsonPath.Parse.Thms
import Silmaril.Formats.Sqlite.JsonPath.Profile.Thms
import Silmaril.Formats.JsonWire.Defs

/-! # Kernel-checked differential examples for `Sqlite.JsonPath`

Mirrors `tests/formats/sqlite-jsonpath/fixtures.json`, verified against pinned
SQLite 3.54.1 (`corpus/sqlite/upstream/sqlite-amalgamation-3540100`).
-/

namespace Silmaril.Formats.Sqlite.JsonPath.Checks

open Silmaril.Formats Silmaril.Formats.Sqlite.JsonPath
open Silmaril.Formats.Sqlite.JsonPath.Parse
open Silmaril.Formats.Sqlite.JsonPath.Profile

attribute [local cbv_eval] RawSyn.toList_nil RawSyn.toList_cons
  RawSyn.toEntries_objNil RawSyn.toEntries_objCons

private inductive Scalar where
  | null
  | bool (b : Bool)
  | int (n : Int)
  | str (s : String)
  deriving DecidableEq, Repr

private def scalarType : Scalar → String
  | .null => "null"
  | .bool true => "true"
  | .bool false => "false"
  | .int _ => "integer"
  | .str _ => "text"

private abbrev Doc := RawJson Scalar
private def jNull : Doc := .scalar .null
private def jInt (n : Int) : Doc := .scalar (.int n)
private def jObj (es : List (String × Doc)) : Doc := RawJson.mapOf es
private def jArr (xs : List Doc) : Doc := RawJson.listOf xs

private def parseAndResolve (doc : Doc) (path : String) :
    Except PathError (Option Doc) :=
  (parsePath path).map (resolve doc)

private def parseAndSet (doc : Doc) (path : String) (v : Doc) : Except PathError Doc :=
  (parsePath path).map (fun p => jsonSet doc p v)

private def parseAndInsert (doc : Doc) (path : String) (v : Doc) : Except PathError Doc :=
  (parsePath path).map (fun p => jsonInsert doc p v)

private def parseAndReplace (doc : Doc) (path : String) (v : Doc) : Except PathError Doc :=
  (parsePath path).map (fun p => jsonReplace doc p v)

private def parseAndRemove (doc : Doc) (path : String) : Except PathError (Option Doc) :=
  (parsePath path).map (jsonRemove doc)

private def parseAndArrayInsert (doc : Doc) (path : String) (v : Doc) : Except PathError Doc :=
  match parsePath path with
  | .error e => .error e
  | .ok p => jsonArrayInsert doc p v

/-! ## Parsing, escaping, and rendering -/

example : parsePath "$" = .ok [] := by cbv
example : parsePath "$.a.b[1]" = .ok [.bareLabel "a", .bareLabel "b", .index 1] := by cbv
example : parsePath "$[01]" = .ok [.index 1] := by cbv
example : parsePath "$[#]" = .ok [.append] := by cbv
example : parsePath "$[#-0]" = .ok [.fromEnd 0] := by cbv
example : parsePath "$[#-1]" = .ok [.fromEnd 1] := by cbv
example : parsePath "$.\"a.b\"" = .ok [.quotedLabel "a.b"] := by cbv
example : parsePath "$.\"\"" = .ok [.quotedLabel ""] := by cbv
example : parsePath "$.\"a\\\"b\"" = .ok [.quotedLabel "a\"b"] := by cbv
example : parsePath "$.\"\\u0061\"" = .ok [.quotedLabel "a"] := by cbv
example : parsePath "$.\"\\uD83D\\uDE00\"" = .ok [.quotedLabel "😀"] := by cbv
example : parsePath "$.a b" = .ok [.bareLabel "a b"] := by cbv
example : parsePath "$.c]d" = .ok [.bareLabel "c]d"] := by cbv
example : parsePath "$.0" = .ok [.bareLabel "0"] := by cbv

-- Malformed paths rejected by strict grammar
example : parsePath "a" = .error .missingRoot := by cbv
example : parsePath "$." = .error (.emptyBareLabel 2) := by cbv
example : parsePath "$.\"a" = .error (.unterminatedQuote 4) := by cbv
example : parsePath "$[-1]" = .error (.invalidArrayIndex 2) := by cbv
example : parsePath "$.\"a\"x" = .error (.unexpectedChar 5 'x') := by cbv

-- Render -> parse round-trips
example : parsePath (renderPath [.bareLabel "a", .quotedLabel "b.c", .index 0, .fromEnd 1, .append]) =
    .ok [.bareLabel "a", .quotedLabel "b.c", .index 0, .fromEnd 1, .append] := by
  simp only [renderPath, renderStep, escapeQuotedLabel, escapeQuotedChar, validBareLabel,
    String.join]
  cbv
example : parsePath (renderPath [.quotedLabel "q\"x\\y\nz"]) =
    .ok [.quotedLabel "q\"x\\y\nz"] := by
  simp only [renderPath, renderStep, escapeQuotedLabel, escapeQuotedChar, String.join]
  cbv

/-! ## Reads, `[#]`, `[#-0]`, `[#-N]`, duplicate keys, and lazy quirks -/

private def arr102030 : Doc := jArr [jInt 10, jInt 20, jInt 30]
private def dupObj : Doc := jObj [("a", jInt 1), ("a", jInt 2)]

example : parseAndResolve arr102030 "$[01]" = .ok (some (jInt 20)) := by cbv
example : parseAndResolve arr102030 "$[#-1]" = .ok (some (jInt 30)) := by cbv
example : parseAndResolve arr102030 "$[#-3]" = .ok (some (jInt 10)) := by cbv
example : parseAndResolve arr102030 "$[#-4]" = .ok none := by cbv
example : parseAndResolve arr102030 "$[#]" = .ok none := by cbv
example : parseAndResolve arr102030 "$[#-0]" = .ok none := by cbv
example : parseAndResolve (jObj [("", jInt 42)]) "$.\"\"" = .ok (some (jInt 42)) := by cbv
example : parseAndResolve (jObj [("😀", jInt 5)]) "$.\"\\uD83D\\uDE00\"" =
    .ok (some (jInt 5)) := by cbv
example : parseAndResolve dupObj "$.a" = .ok (some (jInt 1)) := by cbv

-- Observed SQLite 3.54.1 lazy lookup quirks
example : resolveTextLazy (jObj []) "$[bad]" = .ok none := by cbv
example : resolveTextLazy (jObj []) "$.a[bad]" = .ok none := by cbv
example : resolveTextLazy (jObj [("b", jInt 1)]) "$.\"a\"x" = .ok none := by cbv
example : resolveTextLazy (jObj [("a", jInt 1)]) "$.\"a\"x" =
    .error (.unexpectedChar 5 'x') := by cbv

-- json_type and json_array_length
example : jsonType? scalarType (jObj [("n", jNull)]) [.bareLabel "n"] = some "null" := by cbv
example : jsonType? scalarType (jObj [("n", jNull)]) [.bareLabel "missing"] = none := by cbv
example : jsonArrayLength? (jObj [("a", arr102030)]) [.bareLabel "a"] = some 3 := by cbv
example : jsonArrayLength? (jObj [("a", jInt 1)]) [.bareLabel "a"] = some 0 := by cbv
example : jsonArrayLength? (jObj []) [.bareLabel "a"] = none := by cbv

/-! ## Mutations: insert, replace, set, remove, array_insert -/

private def arr1020 : Doc := jArr [jInt 10, jInt 20]

example : parseAndInsert (jObj [("a", jInt 1)]) "$" (jInt 9) =
    .ok (jObj [("a", jInt 1)]) := by cbv
example : parseAndInsert dupObj "$.a" (jInt 9) = .ok dupObj := by cbv
example : parseAndInsert arr1020 "$[#]" (jInt 30) = .ok arr102030 := by cbv
example : parseAndInsert arr1020 "$[2]" (jInt 30) = .ok arr102030 := by cbv
example : parseAndInsert arr1020 "$[3]" (jInt 30) = .ok arr1020 := by cbv

example : parseAndReplace (jObj [("a", jInt 1)]) "$" (jInt 9) = .ok (jInt 9) := by cbv
example : parseAndReplace (jObj [("a", jInt 1)]) "$.b" (jInt 9) =
    .ok (jObj [("a", jInt 1)]) := by cbv
example : parseAndReplace arr1020 "$[#]" (jInt 30) = .ok arr1020 := by cbv

example : parseAndSet dupObj "$.a" (jInt 9) =
    .ok (jObj [("a", jInt 9), ("a", jInt 2)]) := by cbv
example : parseAndSet arr1020 "$[#-0]" (jInt 30) = .ok arr102030 := by cbv
example : parseAndSet (jObj []) "$.a.b.c" (jInt 1) =
    .ok (jObj [("a", jObj [("b", jObj [("c", jInt 1)])])]) := by cbv
example : parseAndSet (jObj []) "$.a[0]" (jInt 1) =
    .ok (jObj [("a", jArr [jInt 1])]) := by cbv
example : parseAndSet (jObj []) "$.a[1]" (jInt 1) = .ok (jObj []) := by cbv
example : parseAndSet (jArr [jInt 1]) "$[#].a" (jInt 2) =
    .ok (jArr [jInt 1, jObj [("a", jInt 2)]]) := by cbv
example : jsonSetMany (jObj [])
    [([.bareLabel "a"], jInt 1), ([.bareLabel "b"], jInt 2), ([.bareLabel "a"], jInt 3)] =
    jObj [("a", jInt 3), ("b", jInt 2)] := by cbv

example : parseAndRemove (jObj [("a", jInt 1)]) "$" = .ok none := by cbv
example : parseAndRemove dupObj "$.a" = .ok (some (jObj [("a", jInt 2)])) := by cbv
example : jsonRemoveMany (jArr [jInt 0, jInt 1, jInt 2, jInt 3]) [[.index 0], [.index 2]] =
    some (jArr [jInt 1, jInt 2]) := by cbv

example : parseAndArrayInsert (jArr [jInt 1]) "$" (jInt 2) = .ok (jArr [jInt 1]) := by cbv
example : parseAndArrayInsert (jArr [jInt 1, jInt 2, jInt 3]) "$[1]" (jInt 99) =
    .ok (jArr [jInt 1, jInt 99, jInt 2, jInt 3]) := by cbv
example : parseAndArrayInsert (jArr [jInt 1, jInt 2, jInt 3]) "$[#-1]" (jInt 99) =
    .ok (jArr [jInt 1, jInt 2, jInt 99, jInt 3]) := by cbv
example : parseAndArrayInsert (jObj [("a", jInt 1)]) "$.a" (jInt 2) = .error .notArray := by cbv
example : parseAndArrayInsert (jObj []) "$.a[0]" (jInt 2) =
    .ok (jObj [("a", jArr [jInt 2])]) := by cbv
example : parseAndArrayInsert (jObj []) "$.a[0].b" (jInt 2) = .error .notArray := by cbv

/-! ## `JsonPathProfile` bridge checks on `JsonWire` -/

private def wireSample : Option JsonWire.Ast :=
  JsonWire.parse? ⟨"{\"a.b\":[false,true,null]}".toUTF8⟩

example : wireSample.map (fun d => resolveWire d (ofReadPath [.absolute (.key "a.b"), .fromEnd ⟨2, by decide⟩])) =
    some (some (.scalar (some (.bool true)))) := by cbv

end Silmaril.Formats.Sqlite.JsonPath.Checks
