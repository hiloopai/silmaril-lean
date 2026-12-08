# SQLite JSONB binary format

Clean-room Lean 4 specification, checked decoder, canonical encoder, and
equivalence proofs for **SQLite JSONB** (not PostgreSQL JSONB).

## Pinned upstream oracle

* **Source.** Vendored amalgamation
  `corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c` (SQLite 3.54.1),
  SHA-256 `0c657666d819f261cc4007526ad57e1669de9949df7a8ea847aa284a2bf0ee52`
  (`corpus/sqlite/upstream.sha256`), `SQLITE_SOURCE_ID`
  `2026-10-16 14:45:20 555e07ef33f69a0957d24d8e555b702464a131d6f1607f4c3c1e4551e8e6ca76`.
* **Documentation.** SQLite `doc/jsonb.md` and the header comment in
  `sqlite3.c` lines 213795–213893.

Where the prose specification and the C implementation diverge, this module
records both and pins the executable behavior to SQLite 3.54.1.

| SQLite 3.54.1 (`sqlite3.c`) | Lines | Model in `Jsonb` |
|---|---|---|
| JSONB format comment (tags 0–12, reserved 13–15, size forms 0–15) | 213795–213910 | `Tag`, `SizeForm`, `Header` |
| `jsonIsOk[256]` ASCII table | 213988–214011 | `isTextOkByte` |
| `JSON_MAX_DEPTH = 1000` | 214162–214165 | `maxDepth` |
| `jsonbValidityCheck` (strict recursive check) | 215145–215345 | `validPayload`, `checkStrict`, `decodeWith` |
| `jsonbPayloadSizeWide`, `jsonbPayloadSize` | 215897–215998 | `Header.decodePrefix`, `Header.decodeAt` |
| `jsonBytesToBypass`, `jsonUnescapeOneChar` | 216634–216756 | `bypassLineContinuations`, `validText5Payload` |
| `jsonArgIsJsonb` (superficial check + short-text disambiguation) | 217563–217582 | `checkSuperficial` |
| `jsonValidFunc` (`json_valid(X, flags)` bits `0x04` and `0x08`) | 218645–218690 | `ValidityLevel` |

## Declared syntax vs observed SQLite 3.54.1 quirks

1. **8-byte payload size (`X >> 4 == 15`) upper-word restriction.**
   The prose spec declares an unsigned 64-bit big-endian payload size
   (`0 .. 2^64 - 1`). In `jsonbPayloadSizeWide`, SQLite 3.54.1 rejects any
   9-byte header whose upper four size bytes (`aBlob[i+1..i+4]`) are nonzero,
   capping accepted payload sizes at `2^32 - 1` (`maxPayloadSize`).
2. **Non-minimal headers on `NULL`, `TRUE`, `FALSE`.**
   The prose spec states that payload sizes need not be minimal and that
   `NULL`/`TRUE`/`FALSE` have payload size `0`. In `jsonbValidityCheck`,
   SQLite checks `n + sz == 1`, rejecting non-minimal zero-length headers such
   as `0xC0 0x00` under `json_valid(X, 8)`. However, `jsonArgIsJsonb` only
   checks `sz == 0`, so `json_valid(X'C000', 4) = 1` and `json(X'C000') = 'null'`
   while `json_valid(X'C000', 8) = 0`.
3. **Leading zeros in `JSONB_INT`.**
   `JSONB_INT` is described as an RFC 8259 integer literal, but
   `jsonbValidityCheck` only requires optional `'-'` followed by one or more
   ASCII digits. Thus `X'233030'` (`"00"`) passes `json_valid(..., 8) = 1`.
4. **`JSONB_FLOAT` vs `JSONB_FLOAT5`.**
   `JSONB_FLOAT` rejects leading `.` (`".5"`), trailing `.` (`"1."`), and
   leading zeros like `"00.5"`, while `JSONB_FLOAT5` permits them.
5. **Unchecked UTF-8 in text payloads.**
   `jsonIsOk` marks all bytes `0x80..0xFF` as valid, and `JSONB_TEXTRAW`
   returns `0` unconditionally in `jsonbValidityCheck`. None of the four text
   tags (`TEXT`, `TEXTJ`, `TEXT5`, `TEXTRAW`) validate UTF-8 byte sequences at
   the JSONB validity layer.
6. **Unchecked hex digits in `JSONB_TEXT5` `\x` escapes.**
   In `jsonUnescapeOneChar`, `case 'x'` checks `n >= 4` but does not check
   `sqlite3Isxdigit` on the two following bytes. Consequently
   `json_valid(X'495C785A5A', 8) = 1` (`\xZZ`).
7. **Object ordering and duplicate keys.**
   `JSONB_OBJECT` payloads are flat even-length sequences of `(key, value)`
   elements where each key has tag `TEXT` (7), `TEXTJ` (8), `TEXT5` (9), or
   `TEXTRAW` (10). Member order and duplicate keys are preserved verbatim.

## Upstream input validity levels vs checked decoder

SQLite exposes two JSONB validity levels via `json_valid(X, flags)`:

* **`ValidityLevel.superficial` (`flags & 0x04`, `jsonArgIsJsonb`).**
  Checks only the top-level element: non-empty input, tag `0..12`, valid
  top-level header whose `headerLen + payloadSize == totalBytes`, `payloadSize = 0`
  for atomic tags `0..2`, and a short-text disambiguation rule (`sz <= 7` with
  leading byte `'{'`, `'['`, or `'0'..'9'` falls back to strict checking).
  Does *not* inspect nested elements, object key tags, odd object counts, or
  payload syntax (unless disambiguation triggers).
* **`ValidityLevel.strict` (`flags & 0x08`, `jsonbValidityCheck`).**
  Recursively validates every header, boundary, depth (`≤ 1000`), payload
  syntax, object parity, and object key tags (`7..10`). Permits non-minimal
  payload-size headers on tags `3..12`, rejects them on tags `0..2`.
* **`decode` / `decodeCanonical` (our checked decoder).**
  `decode` performs full recursive structural + payload validation matching
  `ValidityLevel.strict` (returning a classified `DecodeError` on failure) and
  materializes a faithful `Node` tree preserving exact tags, raw scalar payload
  bytes, array order, and object member order/duplicates.
  `decodeCanonical` additionally requires every element header to use
  `SizeForm.canonical`.

## Faithful JSON tree projection and primitive policy

`Silmaril.Formats.Sqlite.Jsonb.Json.{Defs,Thms}` connects `Jsonb.Node` to the
existing faithful JSON tree `Silmaril.Formats.Json.Tree.Rfc`
(`Silmaril.Formats.Json.Tree Silmaril.Formats.Json.Decimal`, convertible to
`Silmaril.Formats.Json.Ast` via `Tree.toAst` / `Tree.ofAst`), without any lossy
`Lean.Json` projection:

* `ofJsonTree : Json.Tree.Rfc → Node`
* `toJsonTree? : Node → Option Json.Tree.Rfc`
* `renderJson? : Node → Option String`
* Proved left-inverse: `toJsonTree?_ofJsonTree : toJsonTree? (ofJsonTree t) = some t`
  and end-to-end `decode_encode_ofJsonTree`.

Primitive and structural policy:
* **Object member order & duplicate keys:** preserved verbatim in both `Node`
  (`List (Key × Node)`) and `Json.Tree.Rfc` (`List (Json.Units × Tree.Rfc)`).
* **Strings (`TEXT`, `TEXTJ`, `TEXTRAW`):** projected to UTF-16 `Json.Units`
  (preserving lone surrogates in `TEXTJ`; invalid UTF-8 returns `none`). Wire
  text sub-tag (`TEXT` vs `TEXTJ` vs `TEXTRAW`) and escape spellings (`"a"` vs
  `"\u0061"`) are forgotten by `toJsonTree?`; `ofJsonTree` emits canonical
  `TEXTJ` (`\uXXXX` per code unit).
* **Numbers (`INT`, `FLOAT`):** projected to exact `Json.Decimal` (preserving
  `-0`, arbitrary-precision coefficients, and exponents without binary64
  rounding). Wire number spellings (leading zeros in `JSONB_INT`, `1.25` vs
  `125e-2`, `'e'` vs `'E'`, `'+'` in exponent) are forgotten by `toJsonTree?`;
  `ofJsonTree` emits `INT` when `exponent = 0` and `FLOAT` (`<coeff>e<exp>`)
  otherwise.
* **JSON5-only tags (`INT5`, `FLOAT5`, `TEXT5`):** validated and round-tripped
  at the `Jsonb.Node` binary layer, and explicitly return `none` under the
  strict RFC projection `Json.toJsonTree?` and `Json.renderJson?`. An opt-in,
  feature-gated JSON5-to-RFC normalization projection is provided separately in
  `Silmaril.Formats.Sqlite.Jsonb.Json5.{Defs,Thms}` (`ProjectionMode`,
  `toJsonTreeWith?`, `toJsonTreeJson5`, `NormalizeError`), proved to
  conservatively extend `Json.toJsonTree?` on the entire RFC subset while
  explicitly rejecting `INT5` `≥ 2^64` overflow (`.int5Overflow`), leading-zero
  `FLOAT5` (`.nonRfcFloat5`), and non-hex `\x??` / `\0<digit>` `TEXT5` escapes
  (`.invalidText5Escape`).

## Scope and material gaps

* **Owned here:** SQLite JSONB binary wire model (`Tag`, `SizeForm`, `Header`,
  `Node`, `DecodeError`, `ValidityLevel`), checked decoding, canonical encoding,
  round-trip proofs, faithful `Silmaril.Formats.Json.Tree` correspondence, and
  SQLite 3.54.1 raw-byte oracle fixtures.
* **Out of scope (owned by separate tasks):** JSON path evaluation (`$.a[0]`),
  SQL query/function bridge (`json_extract`, `json_set`, `json_each`,
  `json_tree`), `jq`, JSON Pointer, and PostgreSQL JSONB.
* **EBCDIC builds:** `jsonIsOk` is modeled for `SQLITE_ASCII` (standard builds),
  not `SQLITE_EBCDIC`.
* **`SQLITE_BUG_COMPATIBLE_20250510`:** `\0` followed by a digit in `TEXT5` is
  rejected (stock 3.54.1 default).
