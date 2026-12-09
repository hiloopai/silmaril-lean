# JSON Flavors, Tradeoffs, and Public API Inventory

JSON specifications intentionally leave several semantic choices open (RFC 8259 §§4, 6, 8.2):
whether duplicate object keys are allowed, whether member order is observable, how lone UTF-16
surrogate escapes are handled, and what numeric domain is used. Silmaril makes each choice explicit
in the type and module you import.

## 1. User-facing tradeoffs across flavors

| Flavor | Duplicate keys | Member order | Strings / lone surrogates | Numbers | Exact spelling / CST | Input carrier | Proof status on `main` |
| --- | --- | --- | --- | --- | --- | --- | --- |
| **`Lean.Json`** | Rejected by `Json.parse`; overwritten in `Json.mkObj` / `setObjVal!` | Map-ordered (`Std.TreeMap`) | Lean `String` (scalar Unicode) | `Lean.JsonNumber` (`Int` mantissa, `Nat` exponent; `-0` collapses to `0`) | Discarded | `String` | Core stdlib (no Silmaril RFC byte-language proof) |
| **`JsonWire.Ast`** | Preserved in AST; `JsonWire.Path.resolve` returns `.error (.duplicateKey k)` | Preserved (`KeyedRawJson`) | UTF-16 `Units` (`List UInt16`); lone surrogates retained | Exact `Decimal` (`negative`, `coefficient`, `exponent`; retains `-0` and trailing zeroes); `Number` in JSON5 (`±Infinity`, `NaN`) | `JsonWire.Cst` via `parseCst?` retains exact source & all trivia spans | `Bytes` (`ByteArray` wrapper) | **Proved**: `parse?_isSome_iff` against `JsonBytes.language .rfc8259`; `parse_encode` round-trip |
| **`RawJson` / `KeyedRawJson`** | Preserved; `RawSyn.validate` rejects with `JsonError.duplicateKey` | Preserved (`RawSyn`) | Parametric (`Key`, `Scalar`) | Parametric (`Scalar`) | Depends on `Scalar` | In-memory | **Proved**: `validate_eq_ok_iff`, `dupWitness?_eq_none`, `LawfulMonad` |
| **`Json` (extensional)** | Unrepresentable (`Finset Key`) | Unobservable (extensional equality) | Parametric (`Key`, `Scalar`) | Parametric (`Scalar`) | Depends on `Scalar` | In-memory | **Proved**: `list_congr`, `map_congr`, `LawfulMonad`, `toRaw` |
| **`OrderedJson`** | Unrepresentable (`SortedKeys` implies `WellFormed`) | Strictly increasing key order (`SortedKeys`) | Parametric (`Key`, `Scalar`) | Parametric (`Scalar`) | Data-level canonical representative (not JCS bytes) | In-memory | **Proved**: `SortedKeys.wellFormed`, unique canonical rep |
| **`RfcJson` (`RfcParser`)** | Rejected by `RfcJson.parse?` (via `RawSyn.validate`) | Unobservable (`Json RfcJsonScalar`) | Decoded Lean `String`; lone surrogates rejected | Raw lexeme `String` (`"-0.0"` ≠ `"0"`) | Number spelling retained; whitespace/escapes discarded | `String` (`List Char`) | `RawSyn.validate` proved; parser has kernel-checked examples |
| **`Json` (`Silmaril.Formats.Json.{Defs,Thms,Tree,Profiles,Decode}`)** | Preserved in `Ast`/`Tree`; `Profiles.uniqueKeys` & `Decode.toLean?` reject | Preserved in `Ast`/`Tree`; forgotten by `Decode.toLean?` | UTF-16 `Units`; `Profiles.unicode` & `Decode.toLean?` reject lone surrogates | Exact `Decimal`, `Int` (`parseInteger?`), or `Number` (JSON5) | `parseCst?` retains lossless `Cst` | `Bytes` | `parseCst?_sound`; `Decode` relation laws in `Decode.Thms` |
| **`JsonWithBytes`** | Preserved in `Ordered` (`uniqueKeys` checks); forbidden in `Unordered`/`Sorted` | `Ordered` preserves; `Unordered` forgets; `Sorted` sorts by `String` order | Lean `String` + `.bytes (List UInt8)` scalar | Parametric (default `JsonWire.Decimal`; also `OrderedI64`/`UnorderedI64`) | In-memory only (not a wire CST) | In-memory | Reuses `RawSyn`/`Json`/`OrderedJson` laws + `Traverse.Thms` |
| **`JsonBytes` & `JsonNumbers`** | Accepted by grammar (RFC 8259 §4) | N/A (byte language) | Explicit `Profile`: `.rfc8259` (any `\uXXXX`) vs `.scalarEscapes` (no lone surrogates) | Token languages (`rfc`, `integerToken`, `integralNumber`, `int64`, `uint64`, `safeInteger`, `binary64Integer`, Python non-finite); `Token` CST; exact `Rat`; `parseBinary64?` | `JsonNumbers.Token` retains exact numeric lexeme bytes | `List UInt8` | **Proved**: `textB_iff`, language inclusions & non-inclusions, `Token.render_parse`, `parseBinary64?_of_mem_rfc` |
| **`Dasl.Json`** | Rejected (unique decoded keys required) | Unobservable (`Dasl.Value` dictionary) | Scalar Unicode `String`; lone surrogates rejected | Canonical signed 64-bit integer → `i64`; any other valid number token → `bytes` with exact UTF-8 lexeme | Non-`i64` number spellings retained; `Source.Document` binds exact `KBytes` | `KBytes` / `from_file` / `from_text` | **Proved**: `Source.Document`, `dasl_path%` certificates, `Index.Thms` |
| **`JsonLines.Records`** | Preserved per record (uses `JsonDemo.parse`) | Preserved per record | Scalar Unicode `String`; lone surrogates rejected | Raw lexeme `String` (`JsonDemo.Value.number`) | Number spelling + physical line/byte offsets | `KLBytes` | Line-offset lemmas (`Records.Thms`); content parser is unproved `JsonDemo` |
| **`JsonDemo`** | Preserved (`List (String × Value)`) | Preserved | Scalar Unicode `String`; lone surrogates rejected | Raw lexeme `String` | Token starts (`Lexer`) or spans (`KLexer`); no full CST | `List UInt8` / `KBytes` | Lexer fusion (`lex_eq_scan_filter`); general RFC soundness unproved |
| **`JsonSchema`** | Rejected by loader (`ErrorKind.malformed`) | Member list on `Inst Leaf` | Scalar Unicode (via `JsonWire` + surrogate rejection) | Exact `Rat` (`1.0` equals `1` and has type `integer`) | Discarded after loading | `List UInt8` (UTF-8 JSON or DRISL) | **Proved**: `early_sound`, `eval_mono`, `eval_le_evalA`, `validateJsonText_valid`/`_invalid`, `valid_dasl_iff_json` |

### Key decision traps to watch for

1. **Duplicate keys across parsers and constructors**: `Lean.Json.parse "{\"a\":1,\"a\":2}"` returns
   an error, whereas `Lean.Json.mkObj` overwrites earlier entries in its map. When you need an
   explicit, proved duplicate-key policy over UTF-8 bytes — either preserving duplicates in the AST
   and diagnosing them at lookup (`JsonWire.parse?` + `JsonWire.Path.resolve`) or rejecting them
   with a structured error (`RawSyn.validate` / `JsonError.duplicateKey`, `RfcJson.parse?`,
   `Json.Decode.parseLean?`, `Dasl.Json`) — use the corresponding Silmaril API.
2. **Negative zero and numeric spelling**: `0`, `-0`, `1.0`, and `1e2` are all distinct in
   `JsonWire.Decimal`, `JsonNumbers.Token`, and `RfcJson`, and `-0` keeps its sign bit
   (`0x8000000000000000`) in `JsonNumbers.parseBinary64?`. By contrast, `Lean.JsonNumber`,
   `JsonWire.parseInteger?`, and `JsonSchema`'s `Rat` identify `1e2` with `100` and `-0` with `0`.
3. **Lone UTF-16 surrogates**: `"\uD800"` is valid in RFC 8259 ABNF (`JsonBytes.Profile.rfc8259`,
   `JsonWire.parse?`), where strings are stored as `Units := List UInt16`. Profiles that require
   scalar Unicode (`JsonBytes.Profile.scalarEscapes`, `Json.Profiles.unicode`, `Json.Decode.toLean?`,
   `RfcJson.parse?`, `Dasl.Json`, `JsonDemo`) reject unpaired surrogates.
4. **JSON `null` vs. absent value**: In `RfcJson`, `JsonWire.Ast`, and `Json.Ast`, JSON `null` is
   `.scalar none` (an *inner* `Option` on scalars). Lookup returns `Option` or `Except _ (Option _)`:
   - `some (.scalar none)` / `.ok (some (.scalar none))` means the path exists and holds JSON `null`.
   - `none` / `.ok none` means the path is absent or hit a type/bounds mismatch.
   - `.error (.duplicateKey k)` (in `JsonWire.Path.resolve` / `RawJsonPath.resolve`) means a traversed
     object had multiple members named `k`.
5. **`Silmaril.Formats.Json` vs. `Silmaril.Formats.JsonWire` namespaces**: Both namespaces currently
   define `Decimal`, `Number`, `Units`, `Atom`, `Scalar`, `Ast`, `Dialect`, `parse?`, `parseCst?`,
   and `encode` as distinct types.
   - Prefer **`Silmaril.Formats.JsonWire`** for new byte-parsing, CST, encoding, and path-lookup work:
     it carries the proved RFC 8259 acceptance theorem (`parse?_isSome_iff`), the printer round-trip
     theorem (`parse_encode`), `JsonWire.Path`, and the registered project format `json.rfc8259`.
   - Use **`Silmaril.Formats.Json`** when you need `RawJson` / `Json` / `OrderedJson` / `RfcJson`,
     semantic `Profiles` (`uniqueKeys`, `unicode`, `portableIntegers`, `ijsonMagnitude`),
     nested `Tree`, `Decode.toLean?`/`parseLean?`, or `MultipartData.Json` (`json_data`).

---

## 2. Public API inventory (current `main`)

### Lean core: `Lean.Json`

| Module | Key types & entry points |
| --- | --- |
| `Lean.Data.Json` (re-exports `Basic`, `Parser`, `Printer`, `FromToJson`) | `Lean.Json` (`.null`, `.bool`, `.num`, `.str`, `.arr`, `.obj`), `Lean.JsonNumber`, `json%{ ... }` macro, `ToJson`, `FromJson`, `toJson`, `fromJson?`, `Json.parse`, `Json.compress`, `Json.pretty`, `getObjVal?`, `getObjValD`, `getObjValAs?`, `getArrVal?`, `setObjVal!`, `setObjValAs!`, `mergeObj`, `mkObj` |

### `Silmaril.Formats.JsonWire` (proved wire reader, CST, encoder, paths)

| Module | Key types, functions & theorems |
| --- | --- |
| `Silmaril.Formats.JsonWire.Ast.Defs` | `Decimal`, `Decimal.toInt?`, `Number`, `Units`, `Atom`, `Scalar`, `Ast`, `Syn`, `Dialect` (`.rfc8259`, `.jsonc`, `.json5`), `Event`, `TokenKind`, `Cst`, `events`, `mapNumbers?`, `charUnits`, `stringUnits`, `scalarUnicode`, `unitsChars?`, `unitsString?`, `getMember?`, `getString?` |
| `Silmaril.Formats.JsonWire.Concrete.Defs` / `Thms` | `Span`, `Located`, `Concrete`, `concrete?`, `partitions`, `serialize?`, `Profile`, `restrict`, `IsSlice` |
| `Silmaril.Formats.JsonWire.Defs` | `parse?`, `parseJsonc?`, `parseJson5?`, `parseInteger?`, `parseDecimal?`, `parseCst?`, `IsJsonSlice`, `IsCst` |
| `Silmaril.Formats.JsonWire.Thms` | `parse?_isSome_iff`, `parse?_isSome_iff_isJson`, `parseCst?_sound` |
| `Silmaril.Formats.JsonWire.Encoding.Defs` / `Thms` | `encode`, `encodeInteger`, `encodeJson5`, `render`, `quote`; theorem `parse_encode` |
| `Silmaril.Formats.JsonWire.Path.Defs` / `Thms` | `Path.Step`, `Path.Steps`, scoped `Nat`/`String` coercions (`open scoped Silmaril.Formats.JsonWire.Path`), `Path.LookupError`, `Path.resolveStep`, `Path.resolve`, `Path.get?`, `Path.getD`, `Path.Reaches` |
| `Silmaril.Project.Formats.Json.Defs` | Project format registration `json.rfc8259` (family default `json`) |

### `Silmaril.Formats.Json` (generic raw/extensional/ordered trees, RFC parser, profiles, `Lean.Json` bridge)

| Module | Key types, functions & theorems |
| --- | --- |
| `Silmaril.Formats.Json.Raw` | `JsonIx`, `RawSyn`, `KeyedRawJson`, `RawJson`, `KeyedJsonStep`, `KeyedJsonPath`, `JsonStep`, `JsonPath`, `RawSyn.toList`, `toEntries`, `keys`, `ofList`, `ofEntries`, `size`, `depth`, `scalars`, `mapScalar`, `foldScalars`, `bind`, `RawSyn.get?`, `KeyedRawJson.listOf`, `mapOf`, `LawfulMonad RawJson` |
| `Silmaril.Formats.Json.Extensional` | `Json`, `KeyedJson`, `Json.size`, `depth`, `scalars`, `mapScalar`, `get?`, `bind`, `ofEntries`, `toRaw`, `list_congr`, `map_congr`, `LawfulMonad` |
| `Silmaril.Formats.Json.Ordered` | `RawSyn.WellFormed`, `RawSyn.SortedKeys`, `RawSyn.toJson`, `OrderedJson`, `SortedKeys.wellFormed` |
| `Silmaril.Formats.Json.Validate` | `JsonError` (`.duplicateKey`), `firstDup?`, `RawSyn.dupWitness?`, `RawSyn.validate`, `validate_eq_ok_iff`, `validate_eq_error_iff` |
| `Silmaril.Formats.Json.Rfc` | `RfcJsonAtom`, `RfcJsonScalar`, `RfcJson`, `PartialRfcJson` (`WithBot RfcJson`) |
| `Silmaril.Formats.Json.RfcParser` | `RfcJson.parse? : String → Option RfcJson` (rejects duplicates and lone surrogates) |
| `Silmaril.Formats.Json.RawPath.Defs` / `Thms` | Generic `RawJsonPath.LookupError`, `resolveStepBy`, `resolveBy`, `resolveStep`, `resolve`, `get?`, `getD`, `Reaches`, `resolve_eq_ok_get?_of_wellFormed` |
| `Silmaril.Formats.Json.Defs` / `Thms` / `Encoding.Defs` | `Json.Decimal`, `Json.Number`, `Json.Ast`, `Json.parse?`, `parseJsonc?`, `parseJson5?`, `parseInteger?`, `parseCst?`, `encode`, `encodeInteger`, `encodeJson5` |
| `Silmaril.Formats.Json.Profiles.Defs` | `allStrings`, `allNumbers`, `distinctKeys`, `unicode`, `uniqueKeys`, `containerRoot`, `ijsonMagnitude`, `portableIntegers`, `boundedDecimals`, `parsePortableInteger?` |
| `Silmaril.Formats.Json.Tree.Defs` | Nested `Json.Tree`, `Tree.toAst`, `Tree.ofAst`, `Tree.Refined`, `Tree.refine?`, `Tree.parse?`, `Tree.parsePortableInteger?`, `Tree.encode` |
| `Silmaril.Formats.Json.Decode.Defs` / `Thms` | `Decode.Schema`, `Decode.Certified`, `Decode.toLean?`, `Decode.leanDecode?`, `Decode.parseLean?`, `Decode.fromLean` |
| `Silmaril.Formats.Json.Dasl.Defs` / `Thms` | `JsonDasl.SafeInt`, `SafeJson`, `I64Json`, `BytesAst`, `parseI64?`, `parseSafe?`, DASL codecs |

### `Silmaril.Formats.JsonBytes` & `Silmaril.Formats.JsonNumbers` (byte languages & number models)

| Module | Key types, functions & theorems |
| --- | --- |
| `Silmaril.Formats.JsonBytes.Defs` / `Thms` | `Profile` (`.rfc8259`, `.scalarEscapes`), `language : Profile → Language UInt8`, `Bytes.IsJson`, `language_scalarEscapes_le`, `language_isWellFormed` |
| `Silmaril.Formats.JsonBytes.Decide.Defs` / `Thms` | Reference decision oracle `Decide.textB`, theorem `textB_iff` |
| `Silmaril.Formats.JsonBytes.Depth.Defs` / `Thms` | Depth-bounded `ValueAt`, `languageAt`, `Decide.textAtB` |
| `Silmaril.Formats.JsonNumbers.Defs` / `Thms` | `language p N`, token languages `rfc`, `integerToken`, `integralNumber`, `boundedInteger`, `int64`, `uint64`, `safeInteger`, `binary64Integer`, `withPythonInfinity`, `withPythonNonFinite`, `intValue`, `value : List UInt8 → Rat` |
| `Silmaril.Formats.JsonNumbers.Token.Defs` / `Thms` | Checked number CST `Token`, `Token.parse?`, `Token.render`, `Token.toDecimal`, `Token.denote`, `render_parse`, `denote_parse` |
| `Silmaril.Formats.JsonNumbers.Binary64.Defs` / `Thms` | `Token.roundBinary64`, `parseBinary64? : List UInt8 → Option UInt64`, `parseBinary64?_of_mem_rfc` |

### `Silmaril.Formats.JsonWithBytes`

| Module | Key types & functions |
| --- | --- |
| `Silmaril.Formats.JsonWithBytes.Defs` | `Scalar` (`.null`, `.bool`, `.string`, `.number`, `.bytes`), `Ordered`, `Unordered`, `Sorted`, `OrderedI64`, `UnorderedI64` |
| `Silmaril.Formats.JsonWithBytes.Traverse.Defs` / `Thms` | `traverse?`, `uniqueKeys` |

### Specialized JSON families on `main`

| Family | Public entry points | Purpose |
| --- | --- | --- |
| **DASL JSON & `dasl_json` macro** | `Silmaril.Formats.Dasl.Json.{Defs,Thms,Elab,Certificate.Elab,Source.Thms}` | `dasl_json` (`from_file` / `from_text`, `as_ndjson`, `paths [...]`), `lookup`, `dasl_path%`, `dasl_path` |
| **Inline chunked JSON macro** | `Silmaril.Formats.MultipartData.Json` | `json_data <name> := "<json>" exposing [...]` with kernel-checked `get?_path` theorems |
| **JSON Lines / NDJSON** | `Silmaril.Formats.JsonLines.{Defs,Thms}`, `JsonLines.Records.{Defs,Thms}` | Byte-language `Policy` (`.jsonLines`, `.ndjson`), `frameLang`, `Records.parse` over `KLBytes` |
| **Singular path profiles** | `Silmaril.Formats.JsonPathProfile.{Defs,Thms}` | `Rfc9535.lower`, `SQLite.lowerRead`, `resolve`, `resolveD`, `SQLite.project` |
| **JSON Schema 2020-12** | `Silmaril.Formats.JsonSchema.{Defs,Thms,Annotation.Thms,Load.Defs,Load.Thms,Dasl.Thms}` | `loadBytes`, `validateJsonText`, `validateJsonTextWith`, `validateDrisl`, `ValidA`/`InvalidA` |
| **Streaming events** | `Silmaril.Formats.JsonEvents.{Defs,Thms}` | `Tree`, `Event`, `Tree.toEvents`, `ofEvents?`, `Event.kind`, depth-bound equivalence |
| **Demo parser (`List UInt8` / `KBytes`)** | `Silmaril.Formats.JsonDemo.{Defs,Lexer.Defs,KLexer.Defs,KParser.Defs}` | `lex`, `scan`, `parse`, `klex`, `kparse`, `kparseBytes` (unproved demo) |
