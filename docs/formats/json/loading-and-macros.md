# Loading JSON and Using Macros

This page covers how to construct, load, parse, and print JSON in Silmaril across the flavors
currently on `main`. All snippets below are verified in
[`Silmaril.Formats.Json.DocExamples`](../../../Silmaril/Formats/Json/DocExamples.lean).

## 1. JSON macros on `main`

Silmaril currently has three JSON macro/elaborator facilities, each targeting a different
representation:

| Macro / command | Import | Target type | Input source | Key feature |
| --- | --- | --- | --- | --- |
| `json%{ ... }` | `Lean.Data.Json` | `Lean.Json` | Inline Lean term with `$(expr)` splices | Ergonomic construction for tools and `ToJson`/`FromJson` |
| `json_data` | `Silmaril.Formats.MultipartData.Json` | `MultipartData.Value` (`Json.Ast Json.Decimal`) | Inline UTF-8 string literal | Chunked constant emission for large documents + `exposing` kernel path theorems |
| `dasl_json` | `Silmaril.Formats.Dasl.Json.Elab` | `Dasl.Value` | `from_file "..."` or `from_text "..."` (JSON or `as_ndjson`) | Captures `KBytes`, proves `Source.Document`, publishes `dasl_path%` / `dasl_path` certificates |

### 1.1 `json%{ ... }` for `Lean.Json`

Use Lean's built-in `json%` macro when working with `Lean.Json` in tools, tests, or scripts.
Interpolate any value with a `ToJson` instance using `$(expr)`:

```lean
import Lean.Data.Json

open Lean

structure Config where
  host : String
  port : Nat
  deriving Repr, BEq, ToJson, FromJson

def sampleLeanJson (port : Nat) : Lean.Json :=
  json% {
    host: "localhost",
    port: $(port),
    tags: ["api", "v1"],
    tls: null
  }
```

### 1.2 `json_data` for inline chunked RFC JSON with path proofs

`json_data` parses an inline RFC 8259 string literal at elaboration time with
`Silmaril.Formats.Json.parse?`, rejects duplicate decoded keys throughout the document, emits
bounded chunked constants (so large literals need no raised kernel limits), and generates named
path theorems for every selector in `exposing`:

```lean
import Silmaril.Formats.MultipartData.Json

json_data docExample := r#"[0,1,2,{"hello":[10,20,30]}]"# exposing [3, "hello", 2]

example : docExample.get? docExample_3_hello_2.path = some docExample_3_hello_2 :=
  docExample_3_hello_2.get?_path
```

Selectors accept zero-based `num` array indices, Lean `str` keys, or `utf16[0xd800, ...]` for
exact UTF-16 code units. An empty selector `[]` emits an alias with suffix `__root`.

### 1.3 `dasl_json` for compile-time files or inline text into `Dasl.Value`

`dasl_json` loads JSON (or NDJSON with `as_ndjson`) either from a file relative to the Lean
source file (`from_file "path.json"`) or from an inline string (`from_text "..."`). It certifies
the captured `KBytes` against the projected `Dasl.Value` (`Source.Document`) and registers
checked path equations retrievable via `dasl_path%` and the `dasl_path` tactic:

```lean
import Silmaril.Formats.Dasl.Json.Elab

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
```

In `Dasl.Json`, canonical signed 64-bit integer literals decode to `i64`; any other valid RFC
8259 number token (such as `1E+003` or `-0`) is preserved verbatim as UTF-8 `.bytes`. See
[JSON as DASL values](../../projects/dasl-json.md) for producer/consumer module splits and
incremental build rules.

---

## 2. Parsing and loading from `Bytes`, `String`, and `KLBytes`

### 2.1 `Silmaril.Formats.JsonWire` (proved RFC 8259, JSONC, JSON5, and CST)

`JsonWire` operates on `Bytes` (`⟨text.toUTF8⟩` from a `String`, or `⟨← IO.FS.readBinFile path⟩`
at runtime):

```lean
import Silmaril.Formats.JsonWire.Thms
import Silmaril.Formats.JsonWire.Encoding.Thms

open Silmaril.Formats.JsonWire

def utf8 (s : String) : Bytes := ⟨s.toUTF8⟩

#guard (parse? (utf8 "{\"ok\":[true,-0.25e+3]}")).isSome
#guard (parseJsonc? (utf8 "{ /* comment */ \"a\": 1 }")).isSome
#guard (parseJson5? (utf8 "{ a: Infinity, b: [1, 2,], }")).isSome
#guard (parseInteger? (utf8 "[1e2, -0, 42]")).isSome
#guard (parseInteger? (utf8 "[1.5]")).isNone

-- Lossless concrete syntax (tokens + trivia spans, certified to reassemble to `source`):
example : (parseCst? .rfc8259 (utf8 " { \"x\" : 1 } ")).isSome = true := by cbv

-- Proved acceptance against RFC 8259 over UTF-8 bytes:
example (b : Bytes) : (parse? b).isSome ↔ b.IsJson .rfc8259 :=
  parse?_isSome_iff_isJson b

-- Proved printer/parser round-trip:
example (tree : Ast Decimal) : parse? (encode tree) = some tree :=
  parse_encode tree
```

### 2.2 `Lean.Json.parse` and `FromJson`

For everyday Lean tools and scripts:

```lean
import Lean.Data.Json

open Lean

-- Parse and decode into a `FromJson` structure:
#guard (Lean.Json.parse "{\"host\":\"127.0.0.1\",\"port\":443}" >>=
  fromJson? (α := Config)).toOption == some { host := "127.0.0.1", port := 443 }

-- Caveat: duplicate keys are collapsed silently (first entry wins via `mkObj`):
#guard (Lean.Json.parse "{\"a\":1,\"a\":2}" >>= (·.getObjValAs? Nat "a")).toOption == some 1
```

At runtime, read a file with `IO.FS.readFile path` and pass the resulting `String` to
`Lean.Json.parse`.

### 2.3 Bridging verified parsing to `Lean.FromJson` (`Json.Decode.parseLean?`)

If you already have a `Lean.FromJson` decoder (or any `Lean.Json → Except String A`) but want
explicit duplicate-key and lone-surrogate rejection before decoding, use
`Silmaril.Formats.Json.Decode.parseLean?`:

```lean
import Silmaril.Formats.Json.Decode.Defs

structure Pair where
  a : Nat
  deriving Repr, BEq, Lean.FromJson

#guard (Silmaril.Formats.Json.Decode.parseLean? (Lean.fromJson? (α := Pair))
  ⟨"{\"a\":7}".toUTF8⟩) == some { a := 7 }

-- Duplicate keys are rejected rather than collapsed:
#guard (Silmaril.Formats.Json.Decode.parseLean? (Lean.fromJson? (α := Pair))
  ⟨"{\"a\":1,\"a\":2}".toUTF8⟩) == none
```

### 2.4 Extensional `RfcJson.parse?`

`Silmaril.Formats.RfcJson.parse? : String → Option RfcJson` parses into the extensional
`Json RfcJsonScalar` type, preserving number lexemes as `String` and rejecting duplicate keys
and lone surrogates:

```lean
import Silmaril.Formats.Json.RfcParser

example : (Silmaril.Formats.RfcJson.parse? "[true, -12.50e+2, null]").isSome = true := by
  decide +kernel
example : (Silmaril.Formats.RfcJson.parse? "true trailing").isNone = true := by
  decide +kernel
```

### 2.5 JSON Lines / NDJSON (`JsonLines.Records.parse`)

`Silmaril.Formats.JsonLines.Records.parse` reads a `KLBytes` document record by record with an
explicit framing `Config` (`.strict` for jsonlines.org, `.ndjson` for required final LF,
`.compatible` to skip blank lines):

```lean
import Silmaril.Formats.JsonLines.Records.Thms

def jsonlDoc (bs : List UInt8) : KLBytes :=
  KLBytes.ofBytes (.leaf bs.length (KBytes.leVal bs)) rfl

-- `1 LF 2 LF`
example : Silmaril.Formats.JsonLines.Records.parse .strict (jsonlDoc [0x31, 0x0A, 0x32, 0x0A]) =
    .ok [⟨0, 0, .number "1"⟩, ⟨1, 2, .number "2"⟩] := rfl
```

For byte-level specification of JSON Lines / NDJSON policies (without `JsonDemo`), use
`Silmaril.Formats.JsonLines.language pol p`.

### 2.6 JSON Schema loading and validation

To load a JSON Schema 2020-12 document and validate JSON (or DRISL) instance bytes in one call,
use `Silmaril.Formats.JsonSchema.Load.validateJsonText` (or `loadBytes` + `check`). See
[JSON Schema 2020-12 over JSON and DASL](../../projects/json-schema.md).

---

## 3. Printing and serializing

| Flavor | Printer | Notes |
| --- | --- | --- |
| `Lean.Json` | `Json.compress`, `Json.pretty` | Compact or indented UTF-8 `String` |
| `JsonWire.Ast Decimal` | `JsonWire.encode` | Total structural printer using `\uXXXX` escapes (preserves lone surrogates); proved `parse_encode : parse? (encode tree) = some tree` |
| `JsonWire.Ast Int` / `Number` | `JsonWire.encodeInteger`, `JsonWire.encodeJson5` | Integer and JSON5 structural printers |
| `Json.Ast` / `Json.Tree` | `Json.encode`, `Json.Tree.encode` | Structural printers matching `Silmaril.Formats.Json` |

Neither `JsonWire.encode` nor `Json.encode` is a canonicalization (RFC 8785 JCS): they preserve
member order, duplicates, and exact `Decimal` fields.
