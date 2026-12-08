# Querying, Path Lookup, and Manipulation

This page documents how to query, validate, convert, and transform JSON values using the APIs
currently on `main`. All snippets are verified in
[`Silmaril.Formats.Json.DocExamples`](../../../Silmaril/Formats/Json/DocExamples.lean).

## 1. Querying and path lookup across flavors

| Flavor | Lookup API | Path syntax | Duplicate keys | Present `null` vs. missing |
| --- | --- | --- | --- | --- |
| `Lean.Json` | `getObjVal?`, `getObjValD`, `getObjValAs?`, `getArrVal?` | One step per call (`String` key or `Nat` index) | Rejected by `Json.parse`; overwritten by `mkObj` | `.ok .null` vs `.error ...` (`getObjValD` maps missing to `.null`) |
| `JsonWire.Ast` | `JsonWire.Path.resolve`, `get?`, `getD` | `Steps` (`List JsonStep`), with `open scoped Silmaril.Formats.JsonWire.Path` enabling `[3, "hello", 5]` | `resolve` / `getD` return `.error (.duplicateKey name)`; `get?` returns `none` | `.ok (some (.scalar none))` vs `.ok none` |
| `KeyedRawJson` / `JsonWithBytes.Ordered` | `RawJsonPath.resolve`, `get?`, `getD` | `KeyedJsonPath Key` (`[.index i, .key k]`) | `.error (.duplicateKey k)` | `.ok (some (.scalar ...))` vs `.ok none` |
| `KeyedRawJson` (first-match) | `RawSyn.get?` | `KeyedJsonPath Key` | Returns **first** matching member (lookup convention only) | `some (.scalar ...)` vs `none` |
| `Json` (extensional) | `Json.get?` | `KeyedJsonPath Key` | Impossible (`Finset Key`) | `some (.scalar ...)` vs `none` |
| `JsonWire.Ast` (singular RFC 9535 / SQLite) | `JsonPathProfile.Rfc9535.lower`, `SQLite.lowerRead`, `resolve`, `resolveD`, `SQLite.project` | Decoded RFC 9535 singular query or SQLite path (including negative / from-end indices) | `.error (.duplicateKey name)` | `.ok (some (.scalar none))` vs `.ok none` |
| `Dasl.Json` | `Dasl.Json.lookup`, `dasl_path%`, `dasl_path` | `JsonPath` (or `[ "a", 2 ]` in `dasl_path%`) | Rejected at import | `some .null` vs `none` |

### 1.1 `Lean.Json` lookup

```lean
import Lean.Data.Json

#guard ((sampleLeanJson 8080).getObjValAs? String "host").toOption == some "localhost"
#guard ((sampleLeanJson 8080).getObjValAs? Nat "port").toOption == some 8080
#guard ((sampleLeanJson 8080).getObjVal? "tags" >>= (·.getArrVal? 1)).toOption == some (.str "v1")
#guard ((sampleLeanJson 8080).getObjVal? "tls").toOption == some .null
```

### 1.2 `JsonWire.Path` (checked single-value paths with mixed literals)

Opening the scoped instances `open scoped Silmaril.Formats.JsonWire.Path` lets you write mixed
array-index and string-key paths directly as `[3, "hello", 5]`:

```lean
import Silmaril.Formats.JsonWire.Defs
import Silmaril.Formats.JsonWire.Path.Thms

open Silmaril.Formats.JsonWire
open scoped Silmaril.Formats.JsonWire.Path

private def pathSample : Option (Ast Decimal) :=
  parse? ⟨"[0,1,2,{\"hello\":[0,1,2,3,4,5],\"empty\":null}]".toUTF8⟩

private def dupSample : Option (Ast Decimal) :=
  parse? ⟨"{\"k\":1,\"\\u006b\":2,\"ok\":3}".toUTF8⟩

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
```

Keys are encoded with `stringUnits` and compared by UTF-16 code-unit equality (so `"k"` and
`"\u006b"` collide and trigger `.error (.duplicateKey "k")`). If you need to address a key that
contains an unpaired UTF-16 surrogate, use `RawJsonPath.resolve` directly with a
`KeyedJsonPath Units`.

### 1.3 `RawJsonPath` on `JsonWithBytes` (or any `KeyedRawJson`)

```lean
import Silmaril.Formats.JsonWithBytes.Traverse.Defs
import Silmaril.Formats.Json.RawPath.Thms

private def bytesDoc : JsonWithBytes.Ordered Int64 :=
  RawJson.mapOf [
    ("tag", .scalar (.string "digest")),
    ("raw", .scalar (.bytes [0xDE, 0xAD, 0xBE, 0xEF]))
  ]

#guard JsonWithBytes.uniqueKeys bytesDoc == true

example : RawJsonPath.resolve bytesDoc [.key "raw"] =
    .ok (some (.scalar (.bytes [0xDE, 0xAD, 0xBE, 0xEF]))) := by cbv
```

When a tree is `RawSyn.WellFormed`, `RawJsonPath.resolve_eq_ok_get?_of_wellFormed` proves that
checked `RawJsonPath.resolve` agrees with first-match `RawSyn.get?` on all paths.

### 1.4 Singular RFC 9535 & SQLite read paths (`JsonPathProfile`)

`Silmaril.Formats.JsonPathProfile` lowers decoded singular RFC 9535 queries (including negative
indices such as `$[-1]`) and SQLite single-path reads (such as `$[#-1]`) into a shared `ReadPath`
and resolves it against `JsonWire.Ast`:

```lean
import Silmaril.Formats.JsonPathProfile.Thms
import Silmaril.Formats.JsonWire.Defs

private def arrAst : Option (JsonWire.Ast JsonWire.Decimal) :=
  JsonWire.parse? ⟨"[10,20,30]".toUTF8⟩

example : (JsonPathProfile.Rfc9535.lower [.child [.index (-1)]]).map
    (fun p => arrAst.map (JsonPathProfile.resolve · p)) =
    .ok (some (.ok (some (.scalar (some (.number ⟨false, 30, 0⟩)))))) := by cbv
```

Multi-selector, wildcard, slice, filter, and descendant segments are rejected at admission with
`.nonSingular`. See [Absolute singular JSON reads](../../../Silmaril/Formats/JsonPathProfile/README.md).

---

## 2. Validation, semantic profiles, and conversions

### 2.1 Rejecting duplicates: `RawSyn.validate` → `Json` → `OrderedJson`

`RawSyn.validate` checks `RawSyn.WellFormed` (duplicate-free keys at every object) and converts
a `KeyedRawJson` into an extensional `Json`:

```lean
import Silmaril.Formats.Json.Validate

private def rawDup : RawJson Nat :=
  RawJson.mapOf [("a", .scalar 1), ("a", .scalar 2)]

example : rawDup.validate = .error (.duplicateKey "a") := by
  have h : rawDup.dupWitness? = some "a" := by
    simp [rawDup, RawJson.mapOf, KeyedRawJson.mapOf, RawSyn.dupWitness?, firstDup?]
  unfold RawSyn.validate
  split
  · next k hk => rw [h] at hk; cases hk; rfl
  · next hnone => rw [h] at hnone; cases hnone
```

Once in `Json Scalar Key`, `Json.toRaw` produces the canonical strictly sorted raw tree (which
also satisfies `RawSyn.SortedKeys` for `OrderedJson`).

### 2.2 Checking semantic profiles (`Silmaril.Formats.Json.Profiles`)

`Silmaril.Formats.Json.Profiles.Defs` provides composable `Profile` predicates (`unicode`,
`uniqueKeys`, `containerRoot`, `ijsonMagnitude`, `portableIntegers`, `boundedDecimals`) and
refined tree wrappers (`Tree.refine?`, `parsePortableInteger?`):

```lean
import Silmaril.Formats.Json.Profiles.Defs

#guard (Silmaril.Formats.Json.parsePortableInteger? ⟨"{\"n\":9007199254740991}".toUTF8⟩).isSome
#guard (Silmaril.Formats.Json.parsePortableInteger? ⟨"{\"n\":9007199254740992}".toUTF8⟩).isNone
```

### 2.3 Checking byte languages and number tokens (`JsonBytes`, `JsonNumbers`)

```lean
import Silmaril.Formats.JsonBytes.Decide.Thms
import Silmaril.Formats.JsonNumbers.Binary64.Thms

private def loneSurrogateBytes : List UInt8 := "\"\\uD800\"".toUTF8.toList

example : JsonBytes.Decide.textB .rfc8259 loneSurrogateBytes = true := by decide +kernel
example : JsonBytes.Decide.textB .scalarEscapes loneSurrogateBytes = false := by decide +kernel

#guard ((JsonNumbers.Token.parse? "-0.25E+03".toUTF8.toList).map JsonNumbers.Token.render) ==
  some "-0.25E+03".toUTF8.toList

#guard JsonNumbers.parseBinary64? "-0".toUTF8.toList == some 0x8000000000000000
```

---

## 3. Manipulation and transformation

### 3.1 `Lean.Json` updates and merges

`Lean.Json` provides in-memory update helpers (`setObjVal!`, `setObjValAs!`, `mergeObj`, `mkObj`):

```lean
import Lean.Data.Json

open Lean

def updatedLeanJson : Lean.Json :=
  (sampleLeanJson 8080).setObjVal! "port" (toJson (9090 : Nat))

#guard (updatedLeanJson.getObjValAs? Nat "port").toOption == some 9090
```

### 3.2 Transformations on Silmaril trees (`RawSyn`, `Json`, `JsonWire.Ast`, `JsonWithBytes`)

On Silmaril's verified tree types, the built-in manipulation primitives on `main` are:

- **Constructors**: `KeyedRawJson.listOf`, `KeyedRawJson.mapOf`, `RawJson.listOf`, `RawJson.mapOf`,
  `Json.ofEntries`, `Json.Tree` (`.null`, `.bool`, `.string`, `.number`, `.array`, `.object`).
- **Scalar mapping & monadic substitution**: `RawSyn.mapScalar`, `RawSyn.bind` (`LawfulMonad RawJson`),
  `Json.mapScalar`, `Json.bind` (`LawfulMonad (Json · String)`), `JsonWire.mapNumbers?`,
  `Json.mapNumbers?`.
- **Fallible key/scalar traversal**: `JsonWithBytes.traverse?` (preserves shape and member order
  over any `RawSyn Key Input`).
- **Structural rebuilds**: convert between `Ast` and `List`-backed views using `RawSyn.toList` /
  `ofList`, `RawSyn.toEntries` / `ofEntries`, or `Json.Tree.ofAst` / `Tree.toAst`.

---

## 4. Current gaps and upcoming work

- **No functional update/edit combinators on Silmaril ASTs**: `RawJson`, `Json`, `JsonWire.Ast`,
  and `JsonWithBytes` do not yet ship `setAt?`, `insertMember`, `deleteKey`, or `mergeObj`
  combinators; callers currently rebuild via `RawSyn.toEntries`/`ofEntries` or `Json.Tree`, or use
  `Lean.Json` when verified wire semantics are not required.
- **No term-level literal macro for `JsonWire.Ast` / `RfcJson`**: `json%` targets `Lean.Json`;
  `json_data` and `dasl_json` are command-level elaborators.
- **Related specialized guides**: see [`json-pointer.md`](json-pointer.md) (RFC 6901 JSON
  Pointer, scoped `jptr*` literals, `json_pointer_eval`, and observational extensionality),
  [`jq-query.md`](jq-query.md) (`jq` 1.8.1 query core, scoped `jq"..."`/`jq_cert"..."`, and
  `jq_eval`), and [`jq-cli.md`](jq-cli.md) (`jq` 1.8.1 CLI institution, `JsonCodec`, and
  `Silmaril.Apps.Jq`).
