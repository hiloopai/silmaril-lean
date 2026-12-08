# RFC 6901 JSON Pointer (`Silmaril.Formats.JsonPointer`)

`Silmaril.Formats.JsonPointer` implements RFC 6901 (*JavaScript Object Notation (JSON) Pointer*):
plain syntax (§3), typed evaluation (§4), JSON string literal representation (§5), URI fragment
identifier representation (§6), and strict UTF-8 pointer/document byte APIs over both `Lean.Json`
and a duplicate-preserving `OrderedJson` carrier.

All runnable snippets below are kernel-checked in
[`Silmaril.Formats.JsonPointer.DocExamples`](../../../Silmaril/Formats/JsonPointer/DocExamples.lean);
all 12 RFC 6901 §5 and §6 examples plus edge cases are checked in
[`Silmaril.Formats.JsonPointer.Examples`](../../../Silmaril/Formats/JsonPointer/Examples.lean),
macro/tactic/cache examples are in
[`Silmaril.Formats.JsonPointer.SyntaxExamples`](../../../Silmaril/Formats/JsonPointer/SyntaxExamples.lean),
and observational equivalence / quotient examples are in
[`Silmaril.Formats.JsonPointer.Equiv.Examples`](../../../Silmaril/Formats/JsonPointer/Equiv/Examples.lean).

```sh
lake build --wfail +Silmaril.Formats.JsonPointer.DocExamples \
  +Silmaril.Formats.JsonPointer.Examples +Silmaril.Formats.JsonPointer.SyntaxExamples \
  +Silmaril.Formats.JsonPointer.Thms +Silmaril.Formats.JsonPointer.Tactic \
  +Silmaril.Formats.JsonPointer.Equiv.Thms +Silmaril.Formats.JsonPointer.Equiv.Examples
```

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

## 4. Scoped literals, `json_pointer_eval`, cache reuse, and custom hooks

Import `Silmaril.Formats.JsonPointer.Tactic` (re-exporting `Syntax`, `Simp`, and `Defs`) and open
the scoped literals with `open scoped Silmaril.Formats.JsonPointer.Syntax` (no whitespace between
the prefix and `"`):

| Plain / certified macros | RFC 6901 section | Default type | Certified type (`*_cert` or expected type) |
| --- | --- | --- | --- |
| `jptr"..."` / `jptr_cert"..."` | §3 plain | `JsonPointer` | `ParsedPointer` (`parse source = .ok pointer`) |
| `jptr_frag"..."` / `jptr_frag_cert"..."` | §6 URI fragment | `JsonPointer` | `ParsedUriFragment` (`parseUriFragment source = .ok pointer`) |
| `jptr_str"..."` / `jptr_str_cert"..."` | §5 JSON string | `JsonPointer` | `ParsedJsonStringPointer` (`parseJsonStringLiteral source = .ok pointer`) |

Invalid syntax is rejected at elaboration time with the exact `ParseError`, `UriFragmentError`,
or `JsonStringPointerError` diagnostic.

- **`json_pointer_eval` / `json_pointer_eval [h1, h2, ...]`**: kernel-checked evaluation tactic
  (standard axioms only) backed by the extensible `@[json_pointer_eval]` simp set.
- **Parse-cache reuse**: `ParsedPointer.resolveStr_eq`, `ParsedUriFragment.resolveUriFragment_eq`,
  and `ParsedJsonStringPointer.resolveJsonString_eq` (or `resolve*_of_parse`) bypass string
  reparsing in downstream proofs.
- **Prefix evaluation-cache reuse**: `resolve_push_cached`, `resolve_append_cached`, and
  `resolve_append_error_cached` reuse an already-proved prefix resolution across deeper pointers.
- **Opt-in custom carrier hook**: tag `JsonPointerView.view` equations for any custom carrier
  with `@[json_pointer_eval]` so plain `json_pointer_eval` reduces `resolve` on that carrier.

```lean
import Silmaril.Formats.JsonPointer.Tactic

open Silmaril.Formats.JsonPointer
open scoped Silmaril.Formats.JsonPointer.Syntax

private def certPlain : ParsedPointer := jptr_cert"/foo/0"
private def certFrag : ParsedUriFragment := jptr_frag_cert"#/c%25d"
private def certStr : ParsedJsonStringPointer := jptr_str_cert"\"/k\\\"l\""

private def sampleOrdered : OrderedJson :=
  .object [
    ("foo", .array [.str "bar", .str "baz"]),
    ("c%d", .number "2"),
    ("k\"l", .number "6"),
    ("nested", .object [("x", .number "10"), ("y", .number "20")])
  ]

-- Kernel-checked evaluation on scoped literals:
example : resolve sampleOrdered jptr"/foo/0" = .ok (.str "bar") := by json_pointer_eval
example : resolve sampleOrdered jptr_frag"#/c%25d" = .ok (.number "2") := by json_pointer_eval
example : resolve sampleOrdered jptr_str"\"/k\\\"l\"" = .ok (.number "6") := by json_pointer_eval

-- Parse-cache reuse via certified literals:
example : resolveStr sampleOrdered certPlain.source = .ok (.str "bar") := by
  rw [certPlain.resolveStr_eq]
  json_pointer_eval [certPlain]

-- Prefix evaluation-cache reuse:
private theorem cachedNested :
    resolve sampleOrdered jptr"/nested" =
      .ok (.object [("x", .number "10"), ("y", .number "20")]) := by
  json_pointer_eval

example : resolve sampleOrdered (jptr"/nested".append jptr"/y") = .ok (.number "20") := by
  rw [resolve_append_cached cachedNested]
  json_pointer_eval

-- Opt-in custom carrier hook via `@[json_pointer_eval]`:
private inductive CustomNode where
  | leaf (n : Nat)
  | arr (items : Array CustomNode)
  | obj (fields : List (String × CustomNode))
  deriving BEq, Repr

private instance : JsonPointerView CustomNode where
  view
    | .leaf _ => .scalar
    | .arr xs => .array xs
    | .obj fs => .object fs

@[json_pointer_eval] private theorem customNode_view_leaf (n : Nat) :
    JsonPointerView.view (CustomNode.leaf n) = .scalar := rfl
@[json_pointer_eval] private theorem customNode_view_arr (xs : Array CustomNode) :
    JsonPointerView.view (CustomNode.arr xs) = .array xs := rfl
@[json_pointer_eval] private theorem customNode_view_obj (fs : List (String × CustomNode)) :
    JsonPointerView.view (CustomNode.obj fs) = .object fs := rfl

example :
    resolve (CustomNode.obj [("items", .arr #[.leaf 42, .leaf 99])]) jptr"/items/1" =
      .ok (.leaf 99) := by
  json_pointer_eval
```

---

## 5. Syntax round-trips and observational extensionality (`Thms`, `Obs`)

`Silmaril.Formats.JsonPointer.Thms` proves both syntax round-trip laws (`unescapeToken_escapeToken`,
`parse_render`, `render_injective`, `parse_eq_ok_root_iff`) and pointer-level observational
extensionality:

- **`OrderedJson` biconditional (`orderedJson_extEq_iff_pointerObsEq`)**: two `OrderedJson`
  documents agree on every RFC 6901 JSON Pointer (`PointerObsEq`, matching error or matching
  `ValueKind` + `scalarObs`) **if and only if** they are structurally equivalent up to object
  member ordering and duplicate-key payload erasure (`OrderedJson.ExtEq`).
- **UTF-8 byte documents (`orderedJsonBytes_pointerObsEq_iff`)**: lifts the biconditional to
  raw UTF-8 JSON document bytes (`resolveOrderedJsonBytes`, plus plain/URI-fragment/JSON-string
  byte variants). `nonReflexiveByteDocs_witness` exhibits two distinct UTF-8 JSON byte documents
  (differing in whitespace, key order, and `\u002f` escaping) with distinct `OrderedJson` ASTs
  yet identical RFC 6901 observations on every pointer.
- **Duplicate-key necessity (`duplicateKey_values_unobservable`)**: because RFC 6901 §4 rejects
  any lookup on a duplicated member name with `.duplicateMember step key count` without exposing
  its payloads, `{"a":1,"a":2}` and `{"a":3,"a":4}` are indistinguishable by all JSON Pointers —
  showing why duplicate-free objects are necessary for literal equality.
- **Generic carrier extensionality (`carrier_extensional_of_pointerObsEq`)**: for any
  `JsonPointerView V` satisfying the explicit `ExtensionalJsonCarrier V S` hypotheses (depth
  well-foundedness plus scalar/array/object extensionality), `CarrierPointerObsEq C v₁ v₂`
  implies literal equality `v₁ = v₂`.

---

## 6. Observational equivalence (`PointerEquiv`), opt-in Setoid/Quotient, and `iff`-equality

RFC 6901 pointer evaluation induces a canonical observational equivalence relation
(`Silmaril.Formats.JsonPointer.Equiv.Defs`, `Thms`, `Examples`):

- **Named relations & equivalence proofs**: `PointerEquiv` on `OrderedJson` (alias of
  `PointerObsEq`), `DocumentBytesEquiv` on raw UTF-8 JSON byte documents, and
  `CarrierPointerEquiv C` on any `ExtensionalJsonCarrier V S`, each with an `Equivalence` proof.
- **Opt-in `Setoid` (no global conflict)**: explicit `OrderedJson.pointerSetoid`,
  `DocumentBytes.pointerSetoid`, and `Carrier.pointerSetoid C`, plus a scoped instance under
  `open scoped Silmaril.Formats.JsonPointer.ScopedSetoid` providing `≈`.
- **Quotient constructors & lifted accessors (`PointerQuotient`)**: `PointerQuotient.mk`,
  `PointerQuotient.ofOrderedJsonBytes`, `kind`, `scalarObs`, `resolveObs`, `resolve`,
  `resolveStr`, `resolveUriFragment`, `resolveJsonString`.
- **Reusable congruence**: `pointerEquiv_congr_resolve_ok`, `pointerEquiv_congr_resolve_error`,
  `pointerEquiv_congr_resolve_quot`, `pointerEquiv_congr_resolve{Str,UriFragment,JsonString}_quot`,
  `pointerQuotient_ofOrderedJsonBytes_eq_of_equiv`, and
  `documentBytesEquiv_congr_with{Pointer,UriFragment,JsonString}Bytes`.

```lean
open scoped Silmaril.Formats.JsonPointer.Syntax
open scoped Silmaril.Formats.JsonPointer.ScopedSetoid

example : docAB ≈ docBA := dupFree_keyOrder_counterexample.2
example : PointerQuotient.mk docAB = PointerQuotient.mk docBA :=
  (pointerQuotient_mk_eq_iff docAB docBA).mpr dupFree_keyOrder_counterexample.2
example (x y : CanonicalOrderedJson) : PointerEquiv x.val y.val ↔ x = y :=
  canonicalOrderedJson_pointerEquiv_iff_eq x y
```

### When does `PointerEquiv` coincide with ordinary equality?

- **Exact `iff`-equality on `CanonicalOrderedJson`**: on `OrderedJson` values whose object member
  keys are `StrictlySorted` (both **duplicate-free** and in **canonical `<` order**),
  `orderedJson_pointerEquiv_iff_eq_of_isCanonical` and `canonicalOrderedJson_pointerEquiv_iff_eq`
  prove `PointerEquiv x.val y.val ↔ x = y` (and `canonicalOrderedJson_extensional_carrier`
  instantiates `ExtensionalJsonCarrier` on `CanonicalOrderedJson`).
- **Why each hypothesis is necessary (proved boundary counterexamples)**:
  - **Root-only observation is non-trivial** (`root_obs_does_not_determine_containers`): `{"a": 1}`
    and `{"b": 2}` share the root observation `(.object, none)` yet are not `PointerEquiv`.
  - **Array vs. object numeric labels** (`array_vs_object_numeric_keys_distinct`): `["a", "b"]` and
    `{"0": "a", "1": "b"}` agree on `"0"` and `"1"`, yet differ on `kind`, `"-"`, `"01"`, and `"2"`.
  - **Duplicate-free without canonical key order** (`dupFree_keyOrder_counterexample`):
    `{"a": 1, "b": 2}` and `{"b": 2, "a": 1}` are both duplicate-free and `PointerEquiv`, yet `≠`.
  - **Duplicates erase member payloads** (`duplicateKey_values_unobservable`):
    `{"a": 1, "a": 2}` and `{"a": 3, "a": 4}` are `PointerEquiv` (both return `.duplicateMember 0 "a" 2`), yet `≠`.
  - **`Lean.Json` BST shape** (`leanJson_treeShape_counterexample`): inserting `("a", 1)` and
    `("b", 2)` in opposite orders into `Std.TreeMap.Raw` yields identical `JsonPointerView.view`
    and identical `resolve` on every non-root pointer, yet distinct `Lean.Json` terms because of
    internal BST root differences.

---

## 7. Public API summary

| Module | Key declarations |
| --- | --- |
| [`Silmaril.Formats.JsonPointer.Defs`](../../../Silmaril/Formats/JsonPointer/Defs.lean) | `JsonPointer` (`root`, `ofTokens`, `isEmpty`, `length`, `push`, `append`, `parent?`, `last?`), `ParseError`, `escapeToken`, `unescapeToken`, `parse`, `render`, `ArrayToken`, `ArrayIndexError`, `parseArrayToken`, `ValueKind`, `ValueView`, `ObjectLookup`, `JsonPointerView`, `lookupMembers`, `lookupObject`, `lookupArray`, `ResolveError`, `resolveStep`, `resolve`, `UriFragmentError`, `parseUriFragment`, `parseUriFragmentBody`, `toUriFragment`, `toUriFragmentBody`, `parseUriFragmentBytes`, `toUriFragmentBytes`, `JsonStringPointerError`, `parseJsonStringLiteral`, `toJsonStringLiteral`, `parseJsonStringBytes`, `toJsonStringBytes`, `BytesParseError`, `parseBytes`, `toBytes`, `DocumentError`, `resolveStr`, `resolveUriFragment`, `resolveJsonString`, `parseLeanJsonBytes`, `parseOrderedJsonBytes`, `resolveLeanJsonBytes*`, `resolveOrderedJsonBytes*` |
| [`Silmaril.Formats.JsonPointer.OrderedJson`](../../../Silmaril/Formats/JsonPointer/OrderedJson.lean) | `OrderedJson`, `OrderedJson.parse`, `JsonStringLiteralError`, `JsonStringLiteral.decode`, `JsonStringLiteral.encode` |
| [`Silmaril.Formats.JsonPointer.Utf8`](../../../Silmaril/Formats/JsonPointer/Utf8.lean) | `Utf8Error`, `Utf8.encode`, `Utf8.encodeList`, `Utf8.decode`, `Utf8.decodeList` |
| [`Silmaril.Formats.JsonPointer.Syntax`](../../../Silmaril/Formats/JsonPointer/Syntax.lean), [`Simp`](../../../Silmaril/Formats/JsonPointer/Simp.lean) & [`Tactic`](../../../Silmaril/Formats/JsonPointer/Tactic.lean) | `ParsedPointer`, `ParsedUriFragment`, `ParsedJsonStringPointer`, scoped `jptr`/`jptr_cert`/`jptr_frag`/`jptr_frag_cert`/`jptr_str`/`jptr_str_cert`, `@[json_pointer_eval]`, `json_pointer_eval` / `json_pointer_eval [...]`, parse/prefix cache theorems (`resolveStr_of_parse`, `Parsed*.resolve*_eq`, `resolve_push_cached`, `resolve_append_cached`, `resolve_append_error_cached`) |
| [`Silmaril.Formats.JsonPointer.Obs`](../../../Silmaril/Formats/JsonPointer/Obs.lean) & [`Thms`](../../../Silmaril/Formats/JsonPointer/Thms.lean) | `OrderedScalar`, `OrderedJson.ExtEq`, `ObsResultEq`, `PointerObsEq`, `DocumentObsEq`, `ExtensionalJsonCarrier`, `CarrierPointerObsEq`; theorems `unescapeToken_escapeToken`, `parse_render`, `render_injective`, `orderedJson_extEq_iff_pointerObsEq`, `orderedJsonBytes_pointerObsEq_iff`, `carrier_extensional_of_pointerObsEq`, `nonReflexiveByteDocs_witness`, `duplicateKey_values_unobservable` |
| [`Silmaril.Formats.JsonPointer.Equiv.Defs`](../../../Silmaril/Formats/JsonPointer/Equiv/Defs.lean) & [`Equiv.Thms`](../../../Silmaril/Formats/JsonPointer/Equiv/Thms.lean) | `PointerEquiv`, `DocumentBytesEquiv`, `CarrierPointerEquiv`, `OrderedJson.pointerSetoid`, `DocumentBytes.pointerSetoid`, `Carrier.pointerSetoid`, `ScopedSetoid`, `PointerQuotient` (`mk`, `ofOrderedJsonBytes`, `kind`, `scalarObs`, `resolveObs`, `resolve`, `resolveStr`, `resolveUriFragment`, `resolveJsonString`), `StrictlySorted`, `OrderedJson.IsCanonical`, `CanonicalOrderedJson`, `canonicalOrderedJson_pointerEquiv_iff_eq`, `canonicalOrderedJson_extensional_carrier`, boundary counterexamples |
| [`Silmaril.Formats.JsonPointer.Examples`](../../../Silmaril/Formats/JsonPointer/Examples.lean), [`SyntaxExamples`](../../../Silmaril/Formats/JsonPointer/SyntaxExamples.lean), [`Equiv.Examples`](../../../Silmaril/Formats/JsonPointer/Equiv/Examples.lean) & [`DocExamples`](../../../Silmaril/Formats/JsonPointer/DocExamples.lean) | RFC 6901 §5/§6 regression suite, macro/tactic/cache/hook suite, equivalence/quotient user examples, and runnable examples backing this page |
