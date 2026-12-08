# RFC 6901 JSON Pointer (`Silmaril.Formats.JsonPointer`)

`Silmaril.Formats.JsonPointer` implements RFC 6901 (*JavaScript Object Notation (JSON) Pointer*):
plain syntax (§3), typed evaluation (§4), JSON string literal representation (§5), URI fragment
identifier representation (§6), and strict UTF-8 pointer/document byte APIs over both `Lean.Json`
and a duplicate-preserving `OrderedJson` carrier.

All runnable snippets below are kernel-checked in
[`Silmaril.Formats.JsonPointer.DocExamples`](../../../Silmaril/Formats/JsonPointer/DocExamples.lean);
all 12 RFC 6901 §5 and §6 examples plus edge cases are checked in
[`Silmaril.Formats.JsonPointer.Examples`](../../../Silmaril/Formats/JsonPointer/Examples.lean).

```sh
lake build --wfail +Silmaril.Formats.JsonPointer.DocExamples +Silmaril.Formats.JsonPointer.Examples
```

*(Note: theorem and tactic documentation for `Silmaril.Formats.JsonPointer` will follow once
those modules land on `main`.)*

---

## 1. Three pointer representations (§3, §5, §6)

`JsonPointer := { tokens : List String }` holds decoded reference tokens (`JsonPointer.root` has
`tokens = []`, targeting the whole document; `JsonPointer.ofTokens [""]` targets the empty-string
member `""`). Helpers: `isEmpty`, `length`, `push`, `append`, `parent?`, `last?`.

| Representation | RFC 6901 section | String APIs | UTF-8 `ByteArray` APIs | Error type |
| --- | --- | --- | --- | --- |
| **Plain pointer** (`""`, `"/a~1b/m~0n"`) | §3 | `parse`, `render` (`ToString`), `resolveStr` | `parseBytes`, `toBytes` | `ParseError` / `BytesParseError` |
| **JSON string literal** (`"\"/k\\\"l\""`) | §5 | `parseJsonStringLiteral`, `toJsonStringLiteral`, `resolveJsonString` | `parseJsonStringBytes`, `toJsonStringBytes` | `JsonStringPointerError` |
| **URI fragment identifier** (`"#"`, `"#/c%25d"`) | §6 | `parseUriFragment`, `parseUriFragmentBody`, `toUriFragment`, `toUriFragmentBody`, `resolveUriFragment` | `parseUriFragmentBytes`, `toUriFragmentBytes` | `UriFragmentError` |

### Plain syntax (§3)

- `""` is the root pointer; `"/"` selects the empty member name `""`.
- Any non-empty pointer must start with `'/'` (otherwise `.missingLeadingSlash`).
- Only `~0` (`'~'`) and `~1` (`'/'`) escapes are valid; dangling `'~'` and any other `~x` fail
  with `.danglingTilde` / `.invalidEscape`.

```lean
import Silmaril.Formats.JsonPointer.Defs

open Silmaril.Formats.JsonPointer

example : parse "" = .ok JsonPointer.root := rfl
example : parse "/" = .ok (JsonPointer.ofTokens [""]) := rfl
example : parse "/a~1b/m~0n" = .ok (JsonPointer.ofTokens ["a/b", "m~n"]) := rfl
example : render (JsonPointer.ofTokens ["a/b", "m~n"]) = "/a~1b/m~0n" := rfl

example : parse "foo" = .error (.missingLeadingSlash 'f') := rfl
example : parse "/a~2b" = .error (.invalidEscape 3 '2') := rfl
example : parse "/a~" = .error (.danglingTilde 2) := rfl
```

### JSON string literal representation (§5)

`parseJsonStringLiteral` and `toJsonStringLiteral` separate the two encoding layers cleanly:
decoding first unescapes the RFC 8259 JSON string literal (`\"`, `\\`, `\uXXXX` with surrogate
pairs, rejecting lone surrogates and raw controls) and then parses the resulting string as a
plain §3 JSON Pointer.

```lean
example : parseJsonStringLiteral "\"/k\\\"l\"" = .ok (JsonPointer.ofTokens ["k\"l"]) := rfl
example : toJsonStringLiteral (JsonPointer.ofTokens ["k\"l"]) = "\"/k\\\"l\"" := rfl
```

### URI fragment identifier representation (§6) and `application/json` caveat

`parseUriFragment` enforces the leading `'#'`, validates the RFC 3986 `fragment` character set,
strictly decodes `%XX` percent-escapes, decodes the resulting octets as strict RFC 3629 UTF-8,
and then parses the §3 JSON Pointer. `toUriFragment` renders uppercase `%XX` escapes.

```lean
example : parseUriFragment "#" = .ok JsonPointer.root := rfl
example : parseUriFragment "#/c%25d" = .ok (JsonPointer.ofTokens ["c%d"]) := rfl
example : toUriFragment (JsonPointer.ofTokens ["c%d"]) = "#/c%25d" := rfl
example : parseUriFragment "/foo" = .error .missingLeadingHash := rfl
```

> **RFC 6901 §6 `application/json` caveat:** RFC 6901 §6 explicitly notes that URI fragment
> identifier syntax is **not** defined for the `application/json` media type itself (RFC 8259
> defines no fragment identifier syntax for `application/json`). Fragment JSON Pointers apply
> only to JSON-based media types whose specification explicitly adopts RFC 6901 §6 fragment
> identifiers.

---

## 2. Typed evaluation (`JsonPointerView`), `OrderedJson` vs. `Lean.Json`, and adapters

Evaluation is generic over any JSON value type implementing `JsonPointerView V`:

```lean
class JsonPointerView (V : Type u) where
  view : V → ValueView V  -- .object (List (String × V)) | .array (Array V) | .scalar
```

- **Exact member matching**: `lookupMembers` compares decoded keys character-by-character without
  Unicode NFC/NFD normalization, returning `.unique val`, `.missing`, or `.duplicate count`.
- **Strict array indices (§4)**: `parseArrayToken` accepts only `0` or `[1-9][0-9]*` (rejecting
  leading zeros such as `"01"` with `.leadingZero`) and `"-"` (returning `.afterLast`, which
  fails resolution with `.afterLastArrayElement`).
- **Structured errors (`ResolveError`)**: `notAContainer`, `missingMember`, `duplicateMember`,
  `invalidArrayIndex`, `afterLastArrayElement`, and `arrayIndexOutOfBounds` — each tagged with
  the 0-based `step` index.

### `OrderedJson` (duplicate-preserving) vs. `Lean.Json`

| Carrier | Duplicate object keys | Key order | Notes |
| --- | --- | --- | --- |
| **`Silmaril.Formats.JsonPointer.OrderedJson`** | **Preserved** by `OrderedJson.parse`; `resolve` reports `.duplicateMember step token count` | Preserved | Lightweight RFC 8259 AST defined in `JsonPointer/OrderedJson.lean` (distinct from `Silmaril.Formats.OrderedJson` in `Json/Ordered.lean`, which is a sorted-key canonical raw tree) |
| **`Lean.Json`** | `Lean.Json.parse` rejects duplicate keys at parse time; `Lean.Json.obj` (`Std.TreeMap.Raw`) cannot store duplicates | Sorted (`Ord String`) | Convenient for in-memory `Lean.Json` values; use `OrderedJson` when RFC 6901 §4 `.duplicateMember` errors must be observed on raw JSON documents |

```lean
private def sampleLean : Lean.Json :=
  Lean.Json.obj <| Std.TreeMap.Raw.ofList [
    ("foo", Lean.Json.arr #[Lean.Json.str "bar", Lean.Json.str "baz"]),
    ("a/b", Lean.Json.num 1),
    ("k\"l", Lean.Json.num 6)
  ] compare

example : resolveStr sampleLean "/foo/0" = .ok (Lean.Json.str "bar") := rfl
example : resolveUriFragment sampleLean "#/a~1b" = .ok (Lean.Json.num 1) := rfl
example : resolveJsonString sampleLean "\"/k\\\"l\"" = .ok (Lean.Json.num 6) := rfl

-- Array index rules: leading zeros and `"-"` produce distinct `ResolveError`s:
example :
    resolveStr sampleLean "/foo/01" =
      .error (.resolve (.invalidArrayIndex 1 "01" .leadingZero)) := rfl
example :
    resolveStr sampleLean "/foo/-" =
      .error (.resolve (.afterLastArrayElement 1)) := rfl

-- Duplicate-preserving `OrderedJson` observes RFC 6901 §4 duplicate-member errors:
private def dupDocBytes : ByteArray :=
  Utf8.encode "{\"k\":1,\"k\":2,\"ok\":3}"

example :
    resolveOrderedJsonBytesWithPointerBytes dupDocBytes (Utf8.encode "/k") =
      .error (.resolve (.duplicateMember 0 "k" 2)) := rfl
example :
    resolveOrderedJsonBytesWithPointerBytes dupDocBytes (Utf8.encode "/ok") =
      .ok (.number "3") := rfl
```

### Adapter notes for other Silmaril JSON carriers

To resolve RFC 6901 pointers against another Silmaril JSON carrier (such as `JsonWire.Ast`,
`Json.Tree`, `RawJson`, or `JsonWithBytes`), implement a `JsonPointerView` instance providing
`view : V → ValueView V`:

- Preserve all object entries in `.object members` if you want `.duplicateMember` detection to
  trigger on duplicate keys.
- For UTF-16 `Units`-keyed carriers (`JsonWire.Ast`, `Json.Ast`, `Json.Tree`), decide explicitly
  how unpaired surrogate keys are handled when projecting `Units` to `String` (note that RFC 6901
  tokens are Unicode scalar `String`s).

---

## 3. UTF-8 pointer and document byte APIs

All byte APIs enforce strict RFC 3629 UTF-8 (`Utf8.decode`, rejecting overlong encodings,
surrogates, and truncated sequences, with **no BOM stripping**):

| Target carrier | Document parse | Resolve with parsed `JsonPointer` | Resolve with plain / URI-fragment / JSON-string bytes |
| --- | --- | --- | --- |
| `Lean.Json` | `parseLeanJsonBytes` | `resolveLeanJsonBytes` | `resolveLeanJsonBytesWithPointerBytes`, `resolveLeanJsonBytesWithUriFragmentBytes`, `resolveLeanJsonBytesWithJsonStringBytes` |
| `OrderedJson` | `parseOrderedJsonBytes` | `resolveOrderedJsonBytes` | `resolveOrderedJsonBytesWithPointerBytes`, `resolveOrderedJsonBytesWithUriFragmentBytes`, `resolveOrderedJsonBytesWithJsonStringBytes` |

```lean
private def utf8DocBytes : ByteArray :=
  Utf8.encode "{\"foo\":[\"bar\",\"baz\"],\"c%d\":2}"

example :
    resolveOrderedJsonBytesWithUriFragmentBytes utf8DocBytes (Utf8.encode "#/c%25d") =
      .ok (.number "2") := rfl

example :
    resolveOrderedJsonBytesWithJsonStringBytes utf8DocBytes (Utf8.encode "\"/foo/1\"") =
      .ok (.str "baz") := rfl
```

---

## 4. Public API summary

| Module | Key declarations |
| --- | --- |
| [`Silmaril.Formats.JsonPointer.Defs`](../../../Silmaril/Formats/JsonPointer/Defs.lean) | `JsonPointer` (`root`, `ofTokens`, `isEmpty`, `length`, `push`, `append`, `parent?`, `last?`), `ParseError`, `escapeToken`, `unescapeToken`, `parse`, `render`, `ArrayToken`, `ArrayIndexError`, `parseArrayToken`, `ValueKind`, `ValueView`, `ObjectLookup`, `JsonPointerView`, `lookupMembers`, `lookupObject`, `lookupArray`, `ResolveError`, `resolveStep`, `resolve`, `UriFragmentError`, `parseUriFragment`, `parseUriFragmentBody`, `toUriFragment`, `toUriFragmentBody`, `parseUriFragmentBytes`, `toUriFragmentBytes`, `JsonStringPointerError`, `parseJsonStringLiteral`, `toJsonStringLiteral`, `parseJsonStringBytes`, `toJsonStringBytes`, `BytesParseError`, `parseBytes`, `toBytes`, `DocumentError`, `resolveStr`, `resolveUriFragment`, `resolveJsonString`, `parseLeanJsonBytes`, `parseOrderedJsonBytes`, `resolveLeanJsonBytes*`, `resolveOrderedJsonBytes*` |
| [`Silmaril.Formats.JsonPointer.OrderedJson`](../../../Silmaril/Formats/JsonPointer/OrderedJson.lean) | `OrderedJson`, `OrderedJson.parse`, `JsonStringLiteralError`, `JsonStringLiteral.decode`, `JsonStringLiteral.encode` |
| [`Silmaril.Formats.JsonPointer.Utf8`](../../../Silmaril/Formats/JsonPointer/Utf8.lean) | `Utf8Error`, `Utf8.encode`, `Utf8.encodeList`, `Utf8.decode`, `Utf8.decodeList` |
| [`Silmaril.Formats.JsonPointer.Examples`](../../../Silmaril/Formats/JsonPointer/Examples.lean) & [`DocExamples`](../../../Silmaril/Formats/JsonPointer/DocExamples.lean) | RFC 6901 §5/§6 regression suite and runnable examples backing this page |
