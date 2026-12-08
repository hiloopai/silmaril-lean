module

import Lean.Data.Json
meta import Lean.Data.Json
import Silmaril.Formats.Json.RfcParser
import Silmaril.Formats.Json.Decode.Defs
meta import Silmaril.Formats.Json.Decode.Defs
import Silmaril.Formats.Json.Profiles.Defs
meta import Silmaril.Formats.Json.Profiles.Defs
import Silmaril.Formats.Json.Tree.Defs
import Silmaril.Formats.Json.RawPath.Thms
meta import Silmaril.Formats.Json.RawPath.Defs
import Silmaril.Formats.JsonWire.Thms
meta import Silmaril.Formats.JsonWire.Defs
import Silmaril.Formats.JsonWire.Encoding.Thms
import Silmaril.Formats.JsonWire.Path.Thms
import Silmaril.Formats.JsonBytes.Decide.Thms
import Silmaril.Formats.JsonNumbers.Binary64.Thms
meta import Silmaril.Formats.JsonNumbers.Binary64.Defs
import Silmaril.Formats.JsonWithBytes.Traverse.Defs
meta import Silmaril.Formats.JsonWithBytes.Traverse.Defs
import Silmaril.Formats.JsonLines.Records.Thms
meta import Silmaril.Formats.JsonLines.Records.Defs
import Silmaril.Formats.JsonPathProfile.Thms
meta import Silmaril.Formats.JsonPathProfile.Defs
import Silmaril.Formats.MultipartData.Json
import Silmaril.Formats.Dasl.Json.Elab

/-! # Runnable examples for `docs/formats/json/`

Every snippet documented under `docs/formats/json/` is checked here under
`lake build --wfail +Silmaril.Formats.Json.DocExamples`.
-/

namespace Silmaril.Formats.Json.DocExamples

open Silmaril.Formats

/-! ## 1. Lean core `Lean.Json` (`json%`, `FromJson`, `ToJson`, lookup, update) -/

section LeanJson

open Lean

private structure Config where
  host : String
  port : Nat
  deriving Repr, BEq, ToJson, FromJson

private def sampleLeanJson (port : Nat) : Lean.Json :=
  json% {
    host: "localhost",
    port: $(port),
    tags: ["api", "v1"],
    tls: null
  }

#guard (sampleLeanJson 8080).getObjValAs? String "host" == .ok "localhost"
#guard (sampleLeanJson 8080).getObjValAs? Nat "port" == .ok 8080
#guard ((sampleLeanJson 8080).getObjVal? "tags" >>= (·.getArrVal? 1)) == .ok (.str "v1")
#guard (sampleLeanJson 8080).getObjVal? "tls" == .ok .null

private def updatedLeanJson : Lean.Json :=
  (sampleLeanJson 8080).setObjVal! "port" (toJson (9090 : Nat))

#guard updatedLeanJson.getObjValAs? Nat "port" == .ok 9090

#guard (Lean.Json.parse "{\"host\":\"127.0.0.1\",\"port\":443}" >>= fromJson? (α := Config)) ==
  .ok { host := "127.0.0.1", port := 443 }

-- `Lean.Json.parse` collapses duplicate keys (last entry wins in the underlying map).
#guard (Lean.Json.parse "{\"a\":1,\"a\":2}" >>= (·.getObjValAs? Nat "a")) == .ok 2

end LeanJson

/-! ## 2. `Silmaril.Formats.JsonWire` (proved RFC 8259 / JSONC / JSON5 reader, CST, encoder, paths) -/

section WireJson

open Silmaril.Formats.JsonWire
open scoped Silmaril.Formats.JsonWire.Path

attribute [local cbv_eval] RawSyn.toList_nil RawSyn.toList_cons
  RawSyn.toEntries_objNil RawSyn.toEntries_objCons

private def utf8 (s : String) : Bytes := ⟨s.toUTF8⟩

#guard (parse? (utf8 "{\"ok\":[true,-0.25e+3]}")).isSome
#guard (parseJsonc? (utf8 "{ /* comment */ \"a\": 1 }")).isSome
#guard (parseJson5? (utf8 "{ a: Infinity, b: [1, 2,], }")).isSome
#guard (parseInteger? (utf8 "[1e2, -0, 42]")).isSome
#guard (parseInteger? (utf8 "[1.5]")).isNone

-- Lossless concrete syntax preserves every token and trivia span.
example : (parseCst? .rfc8259 (utf8 " { \"x\" : 1 } ")).isSome = true := by cbv

-- Round-trip theorem: parsing the encoded bytes recovers the exact ordered AST.
example (tree : Ast Decimal) : parse? (encode tree) = some tree :=
  parse_encode tree

-- Acceptance theorem: `parse?` decides membership in `JsonBytes.language .rfc8259`.
example (b : Bytes) : (parse? b).isSome ↔ b.IsJson .rfc8259 :=
  parse?_isSome_iff_isJson b

-- Single-value paths distinguish present `null`, absence, and duplicate keys.
private def pathSample : Option (Ast Decimal) :=
  parse? (utf8 "[0,1,2,{\"hello\":[0,1,2,3,4,5],\"empty\":null}]")

private def dupSample : Option (Ast Decimal) :=
  parse? (utf8 "{\"k\":1,\"\\u006b\":2,\"ok\":3}")

private def five : Ast Decimal := .scalar (some (.number ⟨false, 5, 0⟩))

example : pathSample.map (fun r => Path.resolve r [3, "hello", 5]) =
    some (.ok (some five)) := by cbv
example : pathSample.map (fun r => Path.resolve r [3, "empty"]) =
    some (.ok (some (.scalar none))) := by cbv
example : pathSample.map (fun r => Path.resolve r [3, "missing"]) =
    some (.ok none) := by cbv
example : dupSample.map (fun r => Path.resolve r ["k"]) =
    some (.error (.duplicateKey "k")) := by cbv
example : dupSample.map (fun r => Path.getD r ["missing"] five) =
    some (.ok five) := by cbv

end WireJson

/-! ## 3. `RawJson`, `Json` (extensional), `OrderedJson`, `RfcJson`, `Profiles`, `Decode` -/

section CoreJson

-- `RfcJson.parse?` decodes strings, preserves number lexemes, and rejects duplicate keys.
example : (RfcJson.parse? "{\"x\": 1, \"y\": -0.0}").isSome = true := by decide +kernel
example : (RfcJson.parse? "{\"x\": 1, \"x\": 2}").isNone = true := by
  have h : RfcJson.value? ("{\"x\": 1, \"x\": 2}".toList.length + 1)
      "{\"x\": 1, \"x\": 2}".toList =
      some (.map (.objCons "x" (.scalar (.number "1"))
        (.objCons "x" (.scalar (.number "2")) .objNil)), []) := by cbv
  have hdup : ∃ e, (.map (.objCons "x" (.scalar (.number "1"))
      (.objCons "x" (.scalar (.number "2")) .objNil)) : RawJson RfcJsonScalar).validate =
      .error e :=
    RawSyn.validate_eq_error_iff.mpr (by simp [RawSyn.WellFormed])
  obtain ⟨e, hdup⟩ := hdup
  simp only [RfcJson.parse?, h]
  simp [RfcJson.ws, hdup]
  rfl

-- `RawSyn.validate` explicitly rejects duplicate keys with `JsonError.duplicateKey`.
private def rawDup : RawJson Nat :=
  RawJson.mapOf [("a", .scalar 1), ("a", .scalar 2)]

example : rawDup.validate = .error (.duplicateKey "a") := by
  simp [rawDup, RawJson.mapOf, KeyedRawJson.mapOf, RawSyn.validate, RawSyn.dupWitness?, firstDup?]

-- `Json.Decode.parseLean?` bridges `Json.parse?` to `Lean.fromJson?`, rejecting duplicates.
private structure Pair where
  a : Nat
  deriving Repr, BEq, Lean.FromJson

#guard (Json.Decode.parseLean? (Lean.fromJson? (α := Pair)) ⟨"{\"a\":7}".toUTF8⟩) ==
  some { a := 7 }
#guard (Json.Decode.parseLean? (Lean.fromJson? (α := Pair)) ⟨"{\"a\":1,\"a\":2}".toUTF8⟩) ==
  none

-- Semantic profiles on `Silmaril.Formats.Json`.
#guard (Json.parsePortableInteger? ⟨"{\"n\":9007199254740991}".toUTF8⟩).isSome
#guard (Json.parsePortableInteger? ⟨"{\"n\":9007199254740992}".toUTF8⟩).isNone

end CoreJson

/-! ## 4. `JsonWithBytes` and `RawJsonPath` -/

section WithBytes

private def bytesDoc : JsonWithBytes.Ordered Int64 :=
  RawJson.mapOf [
    ("tag", .scalar (.string "digest")),
    ("raw", .scalar (.bytes [0xDE, 0xAD, 0xBE, 0xEF]))
  ]

#guard JsonWithBytes.uniqueKeys bytesDoc == true
#guard RawJsonPath.resolve bytesDoc [.key "raw"] ==
  .ok (some (.scalar (.bytes [0xDE, 0xAD, 0xBE, 0xEF])))

end WithBytes

/-! ## 5. `JsonBytes` and `JsonNumbers` (surrogates, exact tokens, binary64 rounding) -/

section BytesAndNumbers

-- Lone surrogate escape `\uD800` is valid in `.rfc8259` but rejected in `.scalarEscapes`.
private def loneSurrogateBytes : List UInt8 := "\"\\uD800\"".toUTF8.toList

example : JsonBytes.Decide.textB .rfc8259 loneSurrogateBytes = true := by decide +kernel
example : JsonBytes.Decide.textB .scalarEscapes loneSurrogateBytes = false := by decide +kernel

-- `JsonNumbers.Token.parse?` preserves exact spelling and rational denotation.
#guard ((JsonNumbers.Token.parse? "-0.25E+03".toUTF8.toList).map JsonNumbers.Token.render) ==
  some "-0.25E+03".toUTF8.toList

-- `JsonNumbers.parseBinary64?` rounds an RFC number token to IEEE 754 binary64 bits.
#guard JsonNumbers.parseBinary64? "-0".toUTF8.toList == some 0x8000000000000000

end BytesAndNumbers

/-! ## 6. Silmaril JSON macros: `json_data` and `dasl_json` -/

section Macros

json_data docExample := r#"[0,1,2,{"hello":[10,20,30]}]"# exposing [3, "hello", 2]

example : docExample.get? docExample_3_hello_2.path = some docExample_3_hello_2 :=
  docExample_3_hello_2.get?_path

dasl_json cfgExample from_text r#"{"port":8080,"ratio":1E+003}"#
  paths [port = ["port"], ratio = ["ratio"], missing = ["tls"]]

example : Dasl.Json.Source.Document cfgExample.source .json cfgExample :=
  cfgExample.parsed

example : Dasl.Json.lookup cfgExample [.key "port"] = some (.i64 8080) :=
  dasl_path% cfgExample ["port"]

example : Dasl.Json.lookup cfgExample [.key "ratio"] = some (.bytes "1E+003".toUTF8) :=
  dasl_path% cfgExample ["ratio"]

example : Dasl.Json.lookup cfgExample [.key "tls"] = none := by
  dasl_path cfgExample ["tls"]

end Macros

/-! ## 7. `JsonLines.Records` over `KLBytes` -/

section Lines

private def jsonlDoc (bs : List UInt8) : KLBytes :=
  KLBytes.ofBytes (.leaf bs.length (KBytes.leVal bs)) rfl

-- `1 LF 2 LF`
example : JsonLines.Records.parse .strict (jsonlDoc [0x31, 0x0A, 0x32, 0x0A]) =
    .ok [⟨0, 0, .number "1"⟩, ⟨1, 2, .number "2"⟩] := rfl

end Lines

/-! ## 8. `JsonPathProfile` (RFC 9535 singular & SQLite read paths) -/

section PathProfile

private def arrAst : JsonWire.Ast JsonWire.Decimal :=
  match JsonWire.parse? ⟨"[10,20,30]".toUTF8⟩ with
  | some a => a
  | none => .scalar none

private def lastElemPath : Except JsonPathProfile.Rfc9535.AdmissionError JsonPathProfile.ReadPath :=
  JsonPathProfile.Rfc9535.lower [.child [.index (-1)]]

#guard match lastElemPath with
  | .ok p => JsonPathProfile.resolve arrAst p ==
      .ok (some (.scalar (some (.number ⟨false, 30, 0⟩))))
  | .error _ => false

end PathProfile

end Silmaril.Formats.Json.DocExamples
