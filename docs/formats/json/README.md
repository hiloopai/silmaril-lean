# JSON in Silmaril

Silmaril provides multiple JSON representations because different tasks need different guarantees:
quick Lean tooling, RFC 8259 byte-exact wire parsing with kernel proofs, extensional semantic
trees, compile-time certified fixtures, streaming events, JSON Lines, and JSON Schema validation.

All runnable snippets in this guide are compiled in
[`Silmaril.Formats.Json.DocExamples`](../../../Silmaril/Formats/Json/DocExamples.lean),
[`Silmaril.Formats.JsonPointer.DocExamples`](../../../Silmaril/Formats/JsonPointer/DocExamples.lean),
[`Silmaril.Formats.Jq.DocExamples`](../../../Silmaril/Formats/Jq/DocExamples.lean), and
[`Silmaril.Cli.Jq.DocExamples`](../../../Silmaril/Cli/Jq/DocExamples.lean).

```sh
lake build --wfail +Silmaril.Formats.Json.DocExamples +Silmaril.Formats.JsonPointer.DocExamples \
  +Silmaril.Formats.Jq.DocExamples +Silmaril.Cli.Jq.DocExamples
```

## Guide map

| Page | What it covers |
| --- | --- |
| **Overview** (this page) | Choosing a JSON flavor on `main`, quick orientation, links to deeper project docs |
| [Structural JSON events](events.md) | Ordered AST reconstruction, prefix and complete-input laws |
| [Flavors, tradeoffs, and public API inventory](flavors-and-tradeoffs.md) | Duplicate keys, member order, UTF-16 surrogates, number & byte models, proof status, and module inventory |
| [Loading JSON and using macros](loading-and-macros.md) | `json%`, `json_data`, `dasl_json`, runtime/pure parsing from `String`/`Bytes`/`KLBytes`, and printing |
| [Querying, path lookup, and manipulation](querying-and-manipulation.md) | Single-value paths (`Lean.Json`, `JsonWire.Path`, `RawJsonPath`, `JsonPathProfile`, `dasl_path%`), validation/profiles, tree transforms, and current gaps |
| [RFC 6901 JSON Pointer](json-pointer.md) | `Silmaril.Formats.JsonPointer`: plain (§3), JSON-string (§5), and URI-fragment (§6) syntax, UTF-8 byte APIs, `JsonPointerView`, `OrderedJson` vs. `Lean.Json`, scoped `jptr*` literals, `json_pointer_eval`, cache/hook seams, and observational extensionality |
| [`jq` 1.8.1 query language (core, macros & `jq_eval`)](jq-query.md) | `Silmaril.Formats.Jq`: `parse`/`compile`/`eval`/`run`, ordered `Outcome`, direct `Expr`, `Lean.Json` & `Json.Tree.Rfc` carriers, exact `Num`, scoped `jq"..."`/`jq_cert"..."`, `jq_eval`, cache reuse, and `@[jq_eval]` hooks |
| [`jq` 1.8.1 CLI institution specification](jq-cli.md) | `Silmaril.Cli.Jq` & `Silmaril.Apps.Jq`: option parsing/normalization, exit codes, pure `Backend` (`runFilter` & optional `runFilterStream`), `JsonCodec` reference codec, concrete `Apps.Jq` bridge, and `L1`/`L2`/`L3` levels |
| [Unified JSON & SQLite JSONB querying](sqlite-json-and-jsonb.md) | `Silmaril.Formats.JsonQuery` (`.SqlitePath`, `.Jsonb`): RFC 6901, SQLite 3.54.1 JSON path, and `jq` 1.8.1 over RFC 8259 JSON and SQLite JSONB, checked commutation theorems, examples, and documented parity limits |
| [Categories of JSON variants, formats, and relational interpreters](categories-and-interpreters.md) | `Silmaril.Formats.JsonQuery.Category` & `.Adapters`: `JsonVariant`, `JsonFormat`, joint `PathObs`/`ByteObs` separation, bounded RFC JSON ↔ strict SQLite JSONB format morphisms, relational interpreter graphs, and `jq` path-support limits |

## Quick chooser: which JSON flavor should I use?

| Goal | Recommended flavor | Entry point | Key tradeoff |
| --- | --- | --- | --- |
| Everyday Lean tooling, CLI config, `FromJson`/`ToJson` | `Lean.Json` (Lean core) | `Lean.Data.Json` (`json%`, `Json.parse`) | Ergonomic and fast; no Silmaril byte-language proof; `Json.parse` rejects duplicate keys, while `Json.mkObj` overwrites duplicate keys in the underlying map |
| Verified RFC 8259 / JSONC / JSON5 byte parsing, CST, or printing | `Silmaril.Formats.JsonWire` | `Silmaril.Formats.JsonWire.Thms` (`parse?`, `parseCst?`, `encode`) | Proved exact acceptance of `JsonBytes.language .rfc8259` (`parse?_isSome_iff`) and round-trip (`parse_encode`); keeps order, duplicates, UTF-16 surrogates, and exact `Decimal`s |
| Separate lexical and structural checks | [RFC tokens](tokens.md) | `JsonWire.Tokens.Thms` | Exact payloads and punctuation, prefix and complete reads, proved agreement with `JsonWire.parse?` |
| Extensional mathematical JSON trees (order-independent, no duplicates) | `Silmaril.Formats.Json` / `RfcJson` | `Silmaril.Formats.Json.Extensional`, `Json.RfcParser` | Objects are `Finset`-indexed families; duplicate keys are unrepresentable (`RawSyn.validate` rejects them) |
| Canonical sorted raw representative of an extensional tree | `Silmaril.Formats.OrderedJson` | `Silmaril.Formats.Json.Ordered` | Unique sorted-key raw tree (`SortedKeys` proof); data-level canonicalization, not JCS byte canonicalization |
| Verified parsing into existing `Lean.FromJson` decoders | `Silmaril.Formats.Json.Decode` | `Silmaril.Formats.Json.Decode.Defs` (`parseLean?`, `toLean?`) | Explicit duplicate-key and unpaired-surrogate rejection before handing off to `Lean.Json` |
| Byte-language specs, decidable oracles, nesting depth, or number sublanguages | `Silmaril.Formats.JsonBytes` & `JsonNumbers` | `JsonBytes.Defs`, `JsonBytes.Decide.Thms`, `JsonNumbers.Defs`, `JsonNumbers.Binary64.Thms` | Specification languages (`Language UInt8`), exact number CST (`Token`), and IEEE 754 binary64 rounding |
| In-memory JSON extended with raw byte-string scalars | `Silmaril.Formats.JsonWithBytes` | `JsonWithBytes.Defs`, `JsonWithBytes.Traverse.Defs` | Adds `.bytes (List UInt8)` scalar; ordered, unordered, and sorted views |
| Compile-time inline JSON fixture with kernel-checked path proofs | `json_data` | `Silmaril.Formats.MultipartData.Json` | Chunked constant emission for large inline RFC JSON literals with `exposing` path theorems |
| Compile-time JSON / NDJSON file or literal imported as `Dasl.Value` | `dasl_json` | `Silmaril.Formats.Dasl.Json.Elab` | Captures `KBytes`, certifies `Source.Document`, publishes `dasl_path%` / `dasl_path` path certificates |
| JSON Lines / NDJSON over bytes or `KLBytes` | `Silmaril.Formats.JsonLines` | `JsonLines.Defs` (spec), `JsonLines.Records.Defs` (reader) | Explicit `Policy` / `Config` for final newline, blank lines, and CR handling |
| JSON Schema 2020-12 validation (JSON and DRISL/DASL) | `Silmaril.Formats.JsonSchema` | `JsonSchema.Load.Defs`, `JsonSchema.Load.Thms` | Short-circuit + annotated evaluation (`ValidA` / `InvalidA`) over exact `Rat` numbers |
| Streaming SAX/pull event model | `Silmaril.Formats.JsonEvents` | `JsonEvents.Defs`, `JsonEvents.Thms` | Tree ↔ event-stream bijection and nesting-depth bounds (no byte lexer yet) |
| Standalone teaching / `KBytes` demo parser | `Silmaril.Formats.JsonDemo` | `JsonDemo.Defs`, `JsonDemo.KParser.Defs` | Pure `List UInt8` / `KBytes` demo with token spans; general RFC soundness is unproved |

## Related repository documentation

- [Byte languages of formats: coverage](../languages.md) — proved inclusions and non-inclusions for `JsonBytes`, `JsonNumbers`, and `JsonLines`
- [Checked parsing index](../parsing-index.md) — `JsonNumbers.Token` and `JsonNumbers.Binary64` checked paths
- [JSON as DASL values](../../projects/formats/dasl-json.md) — `dasl_json`, `Source.Document`, physical index, and `dasl_path%`
- [JSON Schema 2020-12 over JSON and DASL](../../projects/formats/json-schema.md) — schema loader, validation semantics, and MASL/Web Tiles
- [Token-partition manifests for JSON and JSON Lines](../../projects/json-partition.md) — `JsonWire.parseCst?` manifests and `KBytes` ropes
- [RFC 8259 JSON parser demo](../../projects/formats/json-parser-demo.md) and [KBytes backend](../../projects/formats/json-kbytes-backend.md) — `JsonDemo` list and `KBytes`/`KTokens` backends
- [Absolute singular JSON reads](../../../Silmaril/Formats/JsonPathProfile/README.md) — RFC 9535 singular and SQLite `json_extract` path lowering
- [Silmaril conventions](../../conventions/README.md) — repo-wide conventions for bytes, parsers, and numbers
