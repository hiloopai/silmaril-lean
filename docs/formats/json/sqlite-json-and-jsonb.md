# Unified JSON & SQLite JSONB Querying (RFC 6901, SQLite JSON Path, `jq`)

This guide covers the neutral query integration in `Silmaril.Formats.JsonQuery`, which
provides reusable **RFC 6901 JSON Pointer**, **SQLite 3.54.1 JSON path**, and **`jq` 1.8.1**
query APIs over both **RFC 8259 JSON** (typed carriers and raw bytes) and **SQLite 3.54.1 JSONB**
(`Sqlite.Jsonb.Node` and raw JSONB blobs), together with checked cross-query and
JSON ↔ JSONB correspondence theorems.

All runnable examples are compiled and checked in:
- [`Silmaril.Formats.JsonQuery.Examples`](../../../Silmaril/Formats/JsonQuery/Examples.lean)
- [`Silmaril.Formats.JsonQuery.SqlitePath.Examples`](../../../Silmaril/Formats/JsonQuery/SqlitePath/Examples.lean)
- [`Silmaril.Formats.JsonQuery.Jsonb.Examples`](../../../Silmaril/Formats/JsonQuery/Jsonb/Examples.lean)

```sh
lake build --wfail \
  +Silmaril.Formats.JsonQuery.Examples \
  +Silmaril.Formats.JsonQuery.SqlitePath.Examples \
  +Silmaril.Formats.JsonQuery.Jsonb.Examples
```

## 1. Module map and upstream pins

| Layer | Module | Role & upstream pin |
| --- | --- | --- |
| Neutral JSON integration | [`Silmaril.Formats.JsonQuery.Thms`](../../../Silmaril/Formats/JsonQuery/Thms.lean) | Unified RFC 6901, `jq`, and `JsonPathProfile` APIs; `JsonPointerView` / `Jq.JsonCarrier` alignment; RFC 6901 ↔ `JsonWire.Path` ↔ `jq` correspondence |
| SQLite JSON path integration | [`Silmaril.Formats.JsonQuery.SqlitePath.Thms`](../../../Silmaril/Formats/JsonQuery/SqlitePath/Thms.lean) | SQLite 3.54.1 JSON path over `JsonWire.Ast` / `Json.Tree.Rfc` / RFC 8259 bytes; four-way correspondence |
| SQLite JSONB integration | [`Silmaril.Formats.JsonQuery.Jsonb.Thms`](../../../Silmaril/Formats/JsonQuery/Jsonb/Thms.lean) | `Sqlite.Jsonb.Node` ↔ `JsonWire.Ast` bridge; RFC 6901, SQLite path (strict text + AST), and `jq` over JSONB blobs; canonical re-encoding invariance |
| SQLite JSON path core & parser | [`Silmaril.Formats.Sqlite.JsonPath.Thms`](../../../Silmaril/Formats/Sqlite/JsonPath/Thms.lean), [`Parse.Thms`](../../../Silmaril/Formats/Sqlite/JsonPath/Parse/Thms.lean) | SQLite 3.54.1 `src/json.c` (`jsonLookupStep`, strict parser, observed lazy lookup, mutations) |
| SQLite JSONB wire codec | [`Silmaril.Formats.Sqlite.Jsonb.Thms`](../../../Silmaril/Formats/Sqlite/Jsonb/Thms.lean) | SQLite 3.54.1 JSONB tags `0..12`, canonical/non-minimal headers, `json_valid(_, 4)` vs `json_valid(_, 8)`, recursive codec round-trip |
| RFC 6901 & equivalence | [`Silmaril.Formats.JsonPointer.Thms`](../../../Silmaril/Formats/JsonPointer/Thms.lean), [`Equiv.Thms`](../../../Silmaril/Formats/JsonPointer/Equiv/Thms.lean) | RFC 6901 §§3–6, `JsonPointerView`, `OrderedJson`, `PointerEquiv` / `PointerQuotient` |
| `jq` 1.8.1 core | [`Silmaril.Formats.Jq.Thms`](../../../Silmaril/Formats/Jq/Thms.lean) | Pinned `jqlang/jq` `jq-1.8.1` core subset, `JsonCarrier`, ordered `Outcome` streams |

**Shared SQLite pin**: SQLite **3.54.1** vendored amalgamation
`corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c`
(SHA-256 `0c657666d819f261cc4007526ad57e1669de9949df7a8ea847aa284a2bf0ee52`,
Fossil `555e07ef33f69a0957d24d8e555b702464a131d6f1607f4c3c1e4551e8e6ca76`).

## 2. Semantic distinctions across query languages

The integration adapters preserve each language's actual semantics rather than erasing
differences:

| Behavior | RFC 6901 (`JsonPointer`) | SQLite 3.54.1 (`Sqlite.JsonPath`) | `jq` 1.8.1 (`Formats.Jq`) |
| --- | --- | --- | --- |
| Duplicate object key `{"k":1,"k":2}` | `.error (.duplicateMember step "k" 2)` | **First-match** (`some 1`) | **Last-wins** (`Outcome.pure 2`) |
| Present `null` vs. missing key | `.ok null` vs. `.error (.missingMember ...)` | `some null` vs. `none` | `Outcome.pure null` for both |
| Out-of-bounds array index | `.error (.arrayIndexOutOfBounds ...)` | `none` | `Outcome.pure null` |
| End-relative array index | Unsupported (`"-"` → `.afterLastArrayElement`) | `$[#-1]` (last); `$[#]` & `$[#-0]` → `none` | `.[-1]` (last) |
| Key `"0"` on `{"0": 42}` | `"/0"` dispatches by container → `.ok 42` | `$.0` / `$."0"` → `some 42`; `$[0]` → `none` | `.["0"]` → `42`; `.[0]` → `EvalError.typeError` |
| Multi-value / error streams | Single value or `ResolveError` | Single `Option` (or `PathError`) | Ordered `Jq.Outcome` (`outputs : List V`, `error? : Option EvalError`, preserving pre-error outputs) |

## 3. Stage separation (errors are never conflated)

Every byte/text entry point separates document errors, query parse errors, and evaluation
outcomes:

- **RFC 8259 JSON bytes**:
  - `JsonDocError`: `invalidUtf8`, `invalidJson`, or `invalidRfc8259Bytes`.
  - `PointerEvalError`: `.doc`, `.query` (`PointerQueryError`), or `.resolve` (`JsonPointer.ResolveError`).
  - `SqlitePathTextError`: `.doc` (`JsonDocError`) or `.query` (`Sqlite.JsonPath.PathError`);
    evaluation returns `Option (JsonWire.Ast JsonWire.Decimal)`.
  - `JqStageError`: `.doc` (`JsonDocError`) or `.query` (`Jq.ParseError`); runtime
    `Jq.EvalError` remains inside `Jq.Outcome.error?` so pre-error outputs are never lost.
- **SQLite 3.54.1 JSONB bytes**:
  - `JsonbDocError`: `.decode` (`Sqlite.Jsonb.DecodeError`: reserved tag `13..15`, truncated
    header/payload, trailing bytes, non-text object key, odd object elements, max depth,
    `u64` upper-word overflow) vs. `.convert` (`JsonbConvertError`: JSON5 `int5`/`float5`/`text5`,
    non-UTF-8 `textRaw`, or non-RFC number such as leading-zero `int` `"00"`).
  - `JsonbPointerError`, `JsonbSqlitePathError`, and `JsonbJqError` wrap `JsonbDocError`
    separately from query syntax errors and evaluation outcomes.

## 4. Quick examples

### Querying RFC 8259 JSON bytes

```lean
import Silmaril.Formats.JsonQuery.SqlitePath.Thms

open Silmaril.Formats
open Silmaril.Formats.JsonQuery

def sample : Bytes := ⟨"{\"z\":1,\"a/b\":[10,20,30],\"empty\":null}".toUTF8⟩

-- RFC 6901 JSON Pointer:
#check queryPointerStrOnWireBytes sample "/a~1b/2"
-- SQLite 3.54.1 JSON path (parsed AST or strict text via JsonQuery.Jsonb):
#check SqlitePath.queryOnWireBytes sample [.quotedLabel "a/b", .fromEnd 1]
-- jq 1.8.1 core:
#check queryJqOnWireBytes ".\"a/b\"[-1]" sample
```

### Querying raw SQLite 3.54.1 JSONB bytes

```lean
import Silmaril.Formats.JsonQuery.Jsonb.Thms

open Silmaril.Formats
open Silmaril.Formats.JsonQuery.Jsonb

-- Raw SQLite 3.54.1 JSONB for `{"b":2,"a":1,"b":3}`:
def dupJsonb : Bytes :=
  Bytes.ofList [0xcc, 0x0c, 0x17, 0x62, 0x13, 0x32, 0x17, 0x61, 0x13, 0x31, 0x17, 0x62, 0x13, 0x33]

-- SQLite path (first-match → 2), RFC 6901 (duplicateMember), jq (last-wins → 3):
#check querySqlitePathStrOnJsonbBytes dupJsonb "$.b"
#check queryPointerStrOnJsonbBytes dupJsonb "/b"
#check queryJqOnJsonbBytes ".b" dupJsonb
```

### Encoding RFC 8259 JSON to canonical SQLite 3.54.1 JSONB

`encodeWireAstToJsonb` encodes a `JsonWire.Ast JsonWire.Decimal` into canonical SQLite 3.54.1
JSONB bytes (using `JSONB_TEXT` when unescaped, `JSONB_TEXTJ` when escaped, `JSONB_INT` /
`JSONB_FLOAT` for numbers, and preserving object member order and duplicate keys).

## 5. Proved commutation and correspondence theorems

All theorems hold under explicit semantic hypotheses — never assuming byte equality between
JSON and JSONB or between non-minimal and canonical JSONB headers:

- **Carrier isomorphism & commutation** (`Silmaril.Formats.JsonQuery.Thms`):
  - `treeToWireAst_wireAstToTree` / `wireAstToTree_treeToWireAst`: lossless isomorphism
    between `JsonWire.Ast JsonWire.Decimal` and `Json.Tree.Rfc`.
  - `resolve_wireAstToTree`: RFC 6901 resolution commutes with `wireAstToTree`.
- **Four-way cross-query correspondence** (`SqlitePath.four_way_of_wirePath_reaches`):
  On any `JsonWire.Ast JsonWire.Decimal` whose object keys are scalar Unicode
  (`AllKeysScalarUnicode root`), whenever `JsonWire.Path.Reaches root path target` holds
  (which enforces unique matching keys, container match, and in-bounds indices),
  `SqlitePath.queryOnWireAst`, `JsonWire.Path.resolve`, `JsonPointer.resolve`, and `Jq.eval`
  all select `target`.
- **End-relative & typed `Jq.JqPath` correspondence**
  (`SqlitePath.sqlitePath_and_jq_of_profile_resolve_some`,
  `JsonQuery.jq_getPath_of_wirePath_reaches`, `JsonQuery.jq_getPath_of_readPath_resolve_some`):
  Whenever a `JsonPathProfile.SQLite` read path (including `$[#-d]`) admits and resolves to
  `.ok (some target)` on a scalar-Unicode `JsonWire.Ast`, `Sqlite.JsonPath`, `Jq.eval`, and
  typed `Jq.getPath` (`readPathToJqPath` / `jsonPathToJqPath`) all select `target` (while
  still preserving each language's distinct null/missing/duplicate/error behavior outside the
  common fragment).
- **JSONB encode/decode/query commutation** (`Jsonb.query*OnJsonbBytes_encode`):
  For every `n : Sqlite.Jsonb.Node` with `n.WellFormed Sqlite.Jsonb.maxDepth`, querying
  `Sqlite.Jsonb.encode n` agrees with querying `n` directly across RFC 6901, SQLite JSON path,
  and `jq`.
- **Canonical re-encoding invariance** (`Jsonb.query*OnJsonbBytes_reencode`):
  Any valid (possibly non-minimal) JSONB blob `bytes` with `Sqlite.Jsonb.decode bytes = .ok n`
  yields identical RFC 6901, SQLite JSON path, and `jq` query results after canonical
  re-encoding `Sqlite.Jsonb.encode n`.
- **JSON ↔ JSONB semantic correspondence** (`Jsonb.four_way_on_jsonbBytes`,
  `Jsonb.querySqlitePathStrOnJsonbBytes_of_decode_parse`,
  `Jsonb.query*OnJsonbBytesRfc?_encodeRfcTreeToJsonb`):
  Whenever `decodeJsonbToWireAst jbBytes = .ok ast`, querying `jbBytes` agrees with querying
  `JsonWire.encode ast` across RFC 6901, SQLite JSON path (strict and observed lazy lookup),
  and `jq`. Conversely, via `Sqlite.Jsonb.Json.decode_encode_ofJsonTree`, encoding any
  `Json.Tree.Rfc` (within SQLite 3.54.1 depth and `2^32`-byte limits) to JSONB bytes and
  querying via RFC 6901, SQLite JSON path, or `jq` commutes identically with querying the
  original `Json.Tree.Rfc` directly.

## 6. Documented parity limits

1. **Numbers**: `JsonWire.Decimal` and `Jq.Num` are exact arbitrary-precision finite decimals
   (no IEEE-754 binary64 truncation, `NaN`, or `Infinity`). SQLite `json_extract` SQL-level
   storage-class projection (`INTEGER` vs. `REAL`) is separate (`JsonPathProfile.SQLite.project`).
2. **`jq` 1.8.1 subset**: `Silmaril.Formats.Jq` covers the core query subset documented in
   [`jq-query.md`](jq-query.md) (`featureChecklist`); unsupported constructs such as
   `module`/`import`/`include` directives, `$__loc__`, and regex/math/date/I/O builtins are
   explicitly rejected with `Jq.ParseError.unsupported` (or `EvalError.unknownBuiltin`).
3. **JSONB JSON5 & SQLite 3.54.1 quirks**: `Sqlite.Jsonb.decode` faithfully models SQLite
   3.54.1 `json_valid(_, 8)` (including `JSONB_INT5`, `JSONB_FLOAT5`, `JSONB_TEXT5`,
   leading-zero `JSONB_INT`, and arbitrary bytes in `JSONB_TEXTRAW`). Converting to RFC 8259
   `JsonWire.Ast` explicitly diagnoses those non-RFC cases via `JsonbConvertError` rather than
   silently coercing them.
4. **SQLite 3.54.1 lazy path lookup**: `querySqlitePathStrOnJsonbBytes` and
   `querySqlitePathStrOnWireBytes` use the strict grammar (`Sqlite.JsonPath.Parse.parsePath`).
   SQLite 3.54.1's observed interleaved/lazy lookup (`resolveTextLazyBy`) agrees on all valid
   paths (`resolveTextLazyBy_eq_resolveBy_of_parsePath`) but can return `none` on malformed
   tails after a miss or container mismatch (documented in `Silmaril/Formats/Sqlite/JsonPath/Parse/Thms.lean`).
5. **Unpaired UTF-16 surrogates**: `JsonWire.Ast` retains unpaired surrogate escapes; cross-query
   theorems relating UTF-16 `JsonWire.Path` to `String`-keyed RFC 6901 / `jq` explicitly
   require `AllKeysScalarUnicode`.
6. **Object key order on `Lean.Json`**: `Lean.Json.obj` stores keys in sorted `Ord String`
   order (`Json.parse` rejects duplicates). Use `JsonWire.Ast`, `Json.Tree.Rfc`, `OrderedJson`,
   or `Sqlite.Jsonb.Node` whenever member order or duplicate keys must be observed.
