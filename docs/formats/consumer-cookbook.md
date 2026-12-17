# Consumer Cookbook: Bytes, Ordered Prefix Parsing, JSON Number CSTs, and Typed Vocabularies

Task-oriented recipes with standalone, kernel-checked Lean 4 examples built strictly on merged
public headers (`*.Thms`, `*.Defs` where no `Thms` module is needed, and `Silmaril.Formats.Bytes`).

This cookbook is **not** a replacement for the
[Silmaril Conventions handbook](../conventions/README.md) or the
[checked parsing index](parsing-index.md). Use the handbook for defaults, design rationale, and
cross-subsystem laws; use these recipes for minimal public imports, copy-pasteable consumer
patterns, and positive/negative regressions.

| Handbook / reference page | Use it for |
| --- | --- |
| [Bytes, byte arrays, slices, and text boundaries](../conventions/bytes.md) | Choosing between `List UInt8`, `Formats.Bytes`, `KBytes`, `BytesLike`, `Utf8`, and `Ascii.Checked` |
| [Parsers, grammars, tokenizers, and canonical relationships](../conventions/parsers.md) | Choosing across recognizers, `Ebnf`, `ByteParse`, `Grammar.Prefix`, `JsonWire`, and `Vocabulary` |
| [Numbers, integers, and floating point](../conventions/numbers-and-floats.md) | Separating source spelling/CST, exact `ℚ`/`Decimal`, bounded integers, and IEEE 754 floats |
| [Checked parsing index](parsing-index.md) | Commutative diagrams connecting `Literal`, `Vocabulary`, `Grammar.Prefix`, and `JsonNumbers.Token` |
| [Checked ASCII and the tokenizer triangle](ascii-checked.md) | Checked 7-bit ASCII carrier and the Lisp tokenizer adapter |
| [Tiktoken vocabulary fixtures](../projects/tokenization/tiktoken-vocabulary.md) | Source audit, hashes, and exact scope of the `cl100k_base` / `o200k_base` slices |

---

## Start here

Copy this minimal module (it matches the checks in
[`CarrierLookup.lean`](../../Silmaril/Formats/Cookbook/CarrierLookup.lean) and
[`JsonNumberCst.lean`](../../Silmaril/Formats/Cookbook/JsonNumberCst.lean), using only public
headers and no hidden parent namespaces):

```lean
module

import Silmaril.Formats.Bytes
import Silmaril.Formats.Ascii.Checked.Thms
import Silmaril.Formats.JsonNumbers.Token.Thms
import Silmaril.Formats.Tokenization.Vocabulary.Tiktoken.Thms

namespace MyConsumer

open Silmaril.Formats.Ascii.Checked (Text)
open Silmaril.Formats.JsonNumbers (Token)
open Silmaril.Formats.Tokenization.Vocabulary.Tiktoken (cl100kParent)

-- Explicit `.toList` and `.toBytes` lookup in an audited tiktoken slice:
example : cl100kParent.lookupNat? .ordinary (Silmaril.Formats.Bytes.ofList [0x68, 0x65]).toList =
    some 383 := by decide
example : (Text.ofString? "he").bind (fun t => cl100kParent.lookupNat? .ordinary t.toBytes) =
    some 383 := by decide
example : Text.ofString? "€" = none := by decide

-- Lossless RFC 8259 number-token CST vs. exact rational value:
example : (Token.parse? "-0.50E+002".toUTF8.toList).map Token.render =
    some "-0.50E+002".toUTF8.toList := by decide +kernel
example : (Token.parse? "-0.50E+002".toUTF8.toList).map Token.denote =
    some (-50 : ℚ) := by decide +kernel

end MyConsumer
```

Run the checked cookbook suite from the repository root with warnings fatal:

```sh
lake build --wfail +Silmaril.Formats.Cookbook.Checks
```

Check any individual recipe independently:

```sh
lake build --wfail +Silmaril.Formats.Cookbook.BytesAscii
lake build --wfail +Silmaril.Formats.Cookbook.OrderedPrefix
lake build --wfail +Silmaril.Formats.Cookbook.JsonNumberCst
lake build --wfail +Silmaril.Formats.Cookbook.TiktokenVocabulary
lake build --wfail +Silmaril.Formats.Cookbook.CarrierLookup
```

Run repository layout checks (no `axiom`, no `native_decide`, no cross-topic `Proofs`/`Raw`
imports, valid library globs):

```sh
bash scripts/check-layout.sh
```

> **Note on `#guard` vs. `by decide +kernel`:** Under Lean 4's `module` system, importing only a
> public `*.Thms` header supports kernel-checked `example ... := by decide +kernel` / `by decide`
> directly, whereas `#guard` or `#eval` requires adding `meta import ...Defs`. All cookbook
> modules use kernel-checked `example`s so every file depends strictly on public headers.

---

## Which abstraction to pick

| Consumer task | Pick | Exact public header import(s) | Checked recipe |
| --- | --- | --- | --- |
| Compact runtime byte buffer with checked half-open slicing (no clamping) | `Formats.Bytes` | `Silmaril.Formats.Bytes` | [Recipe 1](#recipe-1-bytes-utf-8-vs-scalar-units-and-checked-ascii) |
| Strictly 7-bit ASCII characters/strings without silent truncation | `Ascii.Checked.{Char,Text}` + `Utf8` | `Silmaril.Formats.Ascii.Checked.Thms`, `Silmaril.Formats.Utf8.Thms` | [Recipe 1](#recipe-1-bytes-utf-8-vs-scalar-units-and-checked-ascii) |
| ASCII character classes usable as byte-prefix parsers or scalar regexes | `Grammar.Alphabet.AsciiClass` | `Silmaril.Formats.Grammar.Alphabet.Prefix.Thms` | [Recipe 1](#recipe-1-bytes-utf-8-vs-scalar-units-and-checked-ascii) |
| Ordered `Option` byte-prefix parser with remainder & exact byte split | `Grammar.Prefix.{Parser,Spec,observe}` | `Silmaril.Formats.Grammar.Prefix.Thms` | [Recipe 2](#recipe-2-ordered-byte-prefix-combinators) |
| Nondeterministic / all-results prefix parsing or unbiased CFG spec | `Tokenization.Parser` / `Grammar.Ebnf.Derives` | `Silmaril.Formats.Tokenization.MonadicThms`, `Silmaril.Formats.Grammar.Defs` | [Recipe 2](#recipe-2-ordered-byte-prefix-combinators) |
| Lossless RFC 8259 numeric lexeme CST + exact `ℚ` / unexpanded `Decimal` | `JsonNumbers.Token` | `Silmaril.Formats.JsonNumbers.Token.Thms`, `Silmaril.Formats.JsonNumbers.Thms` | [Recipe 3](#recipe-3-rfc-8259-json-number-token-cst) |
| Sparse/dense typed byte-trie vocabulary, namespace lookup, relational byte segmentation | `Tokenization.Vocabulary.{Compiled,Parse,densify,Tiktoken}` | `Silmaril.Formats.Tokenization.Vocabulary.{Tiktoken,Parse,Densify,Restriction}.Thms` | [Recipe 4](#recipe-4-typed-byte-trie-vocabularies-and-audited-tiktoken-subsets) |
| Querying a compiled trie/tiktoken vocabulary from `Formats.Bytes` or `Ascii.Checked.Text` | Explicit `Formats.Bytes.toList` / `Text.toBytes` | `Silmaril.Formats.Bytes`, `Silmaril.Formats.Ascii.Checked.Thms`, `Silmaril.Formats.Tokenization.Vocabulary.{Tiktoken,Thms}` | [Recipe 5](#recipe-5-explicit-carrier-conversions-into-typed-trie-lookup) |

For binary wire/section parsing with zero-copy `ByteArray` cursors and fixed-width integers
([#6878](https://github.com/hiloopai/silmaril-lean/pull/6878)), see
[`Silmaril.Parse.ByteParse.Thms`](../../Silmaril/Parse/ByteParse/Thms.lean) and
[`Silmaril.Parse.ByteParse.FixedInt.Thms`](../../Silmaril/Parse/ByteParse/FixedInt/Thms.lean)
(documented in [parsers.md](../conventions/parsers.md)).

---

## Relational acceptance vs. deterministic selection vs. source-byte preservation

| Interface | What the model accepts relationally | Which result is selected deterministically | What preserves source spelling / bytes (public theorem) |
| --- | --- | --- | --- |
| `Formats.Bytes` + `Utf8` + `Ascii.Checked` | `Utf8.IsWellFormed`, `Ascii.language` | `Bytes.slice?` returns the exact half-open slice or `none` (never clamps); `Ascii.Checked.{Char,Text}.of*` returns `some` iff every code `< 0x80` | `Bytes.slice?_eq_some_iff`, `Utf8.encode_eq_append`, `Ascii.Checked.Text.utf8_toString`, `Text.ofBytes?_eq_some_iff` |
| `Grammar.Prefix` vs. `Tokenization.Parser` / `Ebnf.Derives` | `Ebnf.Derives` accepts any valid derivation; `Tokenization.Parser` collects all ordered `(value, rest)` pairs; `Prefix.Spec` encodes ordered-choice prefix relations | `Prefix.orElse` retries the right branch only if the left fails, then commits to the first match (no backtracking across a later `bind`); `Prefix.many` repeats greedily and fails on zero progress | `Prefix.observe_iff` certifies `input = consumed ++ result.rest` and `result.stop = consumed.length`, rejecting fabricated remainders; `AsciiClass.observe_manyBytes_iff` preserves matched prefix and untouched suffix |
| `JsonNumbers.Token` | `JsonNumbers.rfc` (whole RFC 8259 number lexeme) and stricter profiles (`integerToken ≤ integralNumber ≤ rfc`) | `Token.parse?` consumes the entire byte list and returns the unique checked CST (`render_injective`) or `none` | `Token.render_parse` and `Token.parse_render` round-trip every byte (sign, fraction trailing zeros, and exponent case, sign, and leading zeros; RFC 8259 rejects leading integer zeros such as `01`); `Token.denote_parse` computes exact `ℚ` (identifying `"1"` with `"1.0e0"` and `"0"` with `"-0"`); `Token.toDecimal` preserves exact decimal fields without expanding `10^e` |
| `Tokenization.Vocabulary` | `Compiled.Parse` admits **all** complete segmentations by nonempty `.ordinary` spellings (no BPE rank, longest-match, or special-token priority) | `Compiled.lookup?` / `lookupNat?` deterministically resolves one exact full byte key within a chosen namespace (`.ordinary` or `.special`); `Compiled.densify` deterministically maps sparse IDs to `0..n-1` in catalog row order | `Compiled.lookup?_eq_some_iff`, `Compiled.decode?_toDense`, `Compiled.parse_slice`, `locate_map`, and `Compiled.locate_toDense` preserve exact byte spellings and half-open byte intervals `[start, stop)` across row inclusion and densification |

---

## Recipe 1: Bytes, UTF-8 vs. scalar units, and checked ASCII

**Checked module:** [`Silmaril/Formats/Cookbook/BytesAscii.lean`](../../Silmaril/Formats/Cookbook/BytesAscii.lean)
(imports: `Silmaril.Formats.Bytes`, `Silmaril.Formats.Ascii.Checked.Thms`,
`Silmaril.Formats.Utf8.Thms`, `Silmaril.Formats.Grammar.Alphabet.Prefix.Thms`)

- **Checked slicing (`Formats.Bytes.slice?`):** `[start, stop)` slices succeed on valid bounds and
  return `none` on out-of-range (`0..6`) or reversed (`4..2`) bounds instead of silently clamping.
  `Bytes.append_inj` cancels concatenation once head lengths agree.
- **Byte count vs. Unicode scalar count (`Utf8`):** `"café"` has 4 `Char` scalars and 5 UTF-8
  bytes (`[0x63, 0x61, 0x66, 0xC3, 0xA9]`). Slicing `[0, 4)` splits `é` and makes
  `String.fromUTF8?` return `none`; `Utf8.encode_eq_append` lifts a byte split back to scalars
  only when both halves satisfy `Utf8.IsWellFormed`.
- **Checked 7-bit ASCII (`Ascii.Checked.{Char,Text}`):** accepts `0x00..0x7F` (including NUL and
  DEL), proves UTF-8 coherence (`Text.utf8_toString`) and `Ascii.language` membership, and rejects
  multi-byte UTF-8 (`"café"`, `[0xC3, 0xA9]`), `0x80`, `128`, and `'Ł'` (`U+0141`, whose low byte
  would otherwise collide with `'A'`).
- **ASCII character classes (`Grammar.Alphabet.digit`):** consumes maximal ASCII digit runs via
  `digit.oneOrMoreBytes` and rejects `0x80` and fullwidth `'９'`.

---

## Recipe 2: Ordered byte-prefix combinators

**Checked module:** [`Silmaril/Formats/Cookbook/OrderedPrefix.lean`](../../Silmaril/Formats/Cookbook/OrderedPrefix.lean)
(imports: `Silmaril.Formats.Grammar.Prefix.Thms`, `Silmaril.Formats.Grammar.Alphabet.Prefix.Thms`,
`Silmaril.Formats.Grammar.Defs`, `Silmaril.Formats.Tokenization.MonadicThms`)

- **Compositional `Models` and exact byte splits (`observe_iff`):** pairs a prefix parser with an
  independent `Spec`, proves `Models` from `bind_models` / `orElse_models` / `literal_models` /
  `oneOf_models` / `take_models`, and turns an `observe` hit into `input = consumed ++ obs.rest`
  at `obs.stop = consumed.length`.
- **Operational remainder vs. full-input parsing:** `observe` leaves trailing bytes in `obs.rest`
  (`"k:98\n"` yields `stop = 4`, `rest = [0x0A]`). An explicit `obs.rest.isEmpty` wrapper accepts
  `"k:98"` and rejects `"k:98\n"`.
- **Deterministic ordered choice vs. relational / list-valued parsing:** on `"abc"` (`[0x61, 0x62, 0x63]`),
  `orElse (literal "a") (fun () => literal "ab")` commits to `"a"` so `bind ... (fun _ => literal "c")`
  returns `none` (reversing the branches succeeds), whereas both `Tokenization.Parser` and
  `Ebnf.Derives` retain `"ab"` and accept `"abc"`.
- **Negative regressions:** bad separators and truncated payloads fail; `many (literal [])` fails
  on zero progress; `observe` rejects fabricated non-suffix remainders.

---

## Recipe 3: RFC 8259 JSON number-token CST

**Checked module:** [`Silmaril/Formats/Cookbook/JsonNumberCst.lean`](../../Silmaril/Formats/Cookbook/JsonNumberCst.lean)
(imports: `Silmaril.Formats.JsonNumbers.Token.Thms`, `Silmaril.Formats.JsonNumbers.Thms`)

- **Lossless whole-token CST:** `Token.parse?` parses one entire RFC 8259 numeric lexeme (no
  surrounding whitespace or delimiters) and preserves sign, integer digits, fraction trailing
  zeros, and exponent marker case, sign, and leading zeros. `Token.render_parse` recovers the
  exact bytes (`"-0.50E+002"`).
- **Raw CST spelling vs. exact rational meaning vs. unexpanded `Decimal`:** `parse? "1" ≠ parse? "1.0e0"`
  and `parse? "0" ≠ parse? "-0"` (`render_injective`), while `Token.denote_parse` evaluates them to
  `1 : ℚ` and `0 : ℚ` (and `"-0.50E+002"` to `-50 : ℚ`). `Token.toDecimal` lowers
  `"1e99999999999999999999"` to `⟨false, 1, 99999999999999999999⟩` without expanding `10^e`.
- **Numeric profile subsets and lexer-compatibility theorem context:** `"1.0"` belongs to
  `JsonNumbers.integralNumber` (exact value `1`) but not `JsonNumbers.integerToken`.
  `Token.parse_isSome_iff_decimal` states equivalence on UTF-8 encodings with `JsonWire`'s
  internal decimal lexer (`JsonWire.Internal.decimal?` is theorem context only, not a recommended
  consumer API; consumers call `Token.parse?` for single number tokens or `JsonWire.parse?` for
  whole JSON texts).
- **Negative regressions:** rejects empty input, surrounding whitespace (`" 1"`, `"1 "`),
  delimiters (`"1,"`, `"[1]"`), leading integer zeros (`"01"`, `"-00.5"`), leading `+` (`"+1"`),
  incomplete fractions/exponents (`".5"`, `"1."`, `"1e"`, `"1e+"`), fullwidth digits (`"１"`), and
  non-finite literals (`"NaN"`, `"Infinity"`, `"-Infinity"`).

---

## Recipe 4: Typed byte-trie vocabularies and audited tiktoken subsets

**Checked module:** [`Silmaril/Formats/Cookbook/TiktokenVocabulary.lean`](../../Silmaril/Formats/Cookbook/TiktokenVocabulary.lean)
(imports: `Silmaril.Formats.Tokenization.Vocabulary.{Tiktoken,Parse,Densify,Restriction}.Thms`)

- **Audited tiktoken slices (`cl100kParent`, `cl100kRestriction`, `o200kParent`):** exact full-key
  lookup separates `.ordinary` and `.special` namespaces while retaining original upstream sparse
  IDs (`"he"` → `383` in `cl100kParent` vs. `273` in `o200kParent`; `"<|endoftext|>"` → `100257` vs.
  `199999`). Demonstrates typed ID round-trips via `create?`, `Catalog.Id.erase`,
  `lookupNat?_create?`, `decode?`, `decodeNat?_erase`, and `lookupBytesLike?` on `ByteArray`.
- **Explicit sparse vs. dense IDs (`Compiled.densify`):** reindexes the 7 sparse rows of
  `cl100kParent` (`[71, 383, 16275, 105, 15406, 100257, 100276]`) to dense `0..6` via
  `toDenseNat?` / `fromDenseNat?` and typed `toDense` / `fromDense`, preserving lookups, decodings,
  parses (`parse_toDense_iff`), and byte spans (`locate_toDense`), while proving
  `¬ cl100kParent.Included cl100kParent.densify` (renumbering ≠ row-preserving inclusion).
- **Relational segmentation and explicit non-BPE scope boundary:** `[0xE2, 0x82]` (ID `16275`) and
  `[0xAC]` (ID `105`) each fail standalone `String.fromUTF8?` yet concatenate to `"€"`. Their
  2-piece parse in `cl100kRestriction.Parse` embeds into `cl100kParent.Parse` and
  `cl100kParent.densify.Parse` while `locate` and `Compiled.parse_slice` preserve byte intervals
  `[4, 6)` and `[6, 7)`. `cl100kParent.Parse` **simultaneously** accepts the 1-piece parse
  `[⟨15406, utf8 "€"⟩]`: `cl100kParent` / `o200kParent` are 7-row audited finite slices of
  tiktoken 0.12.0 and `Compiled.Parse` is purely relational — **tiktoken pre-tokenization, BPE
  merge ranks, and special-token admission policy are outside this model** (not full tiktoken BPE
  equivalence).
- **Failures and misses:** namespace misses (`lookupNat? .ordinary (utf8 "<|endoftext|>") = none`,
  `decodeNat? .ordinary 100257 = none`), missing keys (`utf8 "€"` in `cl100kRestriction`,
  `utf8 "world"` in `cl100kParent`), absent sparse IDs / out-of-range dense positions
  (`create? 15406 = none`, `toDenseNat? 999 = none`, `fromDenseNat? 7 = none`), and duplicate
  ID/spelling rejection by `Compiled.ofRows?`.

---

## Recipe 5: Explicit carrier conversions into typed trie lookup

**Checked module:** [`Silmaril/Formats/Cookbook/CarrierLookup.lean`](../../Silmaril/Formats/Cookbook/CarrierLookup.lean)
(imports: `Silmaril.Formats.Bytes`, `Silmaril.Formats.Ascii.Checked.Thms`,
`Silmaril.Formats.Tokenization.Vocabulary.Tiktoken.Thms`,
`Silmaril.Formats.Tokenization.Vocabulary.Thms`)

`Compiled.lookupBytesLike?` synthesizes `Silmaril.BytesLike` + `BytesToList`, which exist for
`List UInt8`, `ByteArray`, and `{t : KBytes // t.wf = true}`, **not** for `Silmaril.Formats.Bytes`
or `Silmaril.Formats.Ascii.Checked.Text` (passing either directly fails typeclass synthesis).
Rather than adding global instances or coercions, convert explicitly at the lookup call site using
the existing public accessors — and qualify `Silmaril.Formats.Bytes` whenever
`Silmaril.Formats.Tokenization.Bytes` (`List UInt8`) is also open so the two `Bytes` names never
collide:

```lean
-- From `b : Silmaril.Formats.Bytes` (no extra imports, no instances):
cl100kParent.lookup? .ordinary b.toList
cl100kParent.lookupNat? .ordinary b.toList

-- From `t : Silmaril.Formats.Ascii.Checked.Text`:
cl100kParent.lookup? .ordinary t.toBytes
(Text.ofString? "he").bind (fun t => cl100kParent.lookupNat? .ordinary t.toBytes)
```

### Conversion semantics (actual copies and validation)

| Conversion / step | Allocation / copy behavior | Validation behavior | Concrete failure demonstrated in `CarrierLookup.lean` |
| --- | --- | --- | --- |
| `Silmaril.Formats.Bytes.toList` (`b.data.data.toList`) | Allocates a `List UInt8` from the backing `Array UInt8`. (Passing `b.data` to `lookupBytesLike?` runs the same `b.data.data.toList` projection.) | **None** — accepts arbitrary octets `0x00..0xFF`, including multi-byte UTF-8 (`"€"`) and raw non-UTF-8 fragments (`[0xE2, 0x82]`). | Namespace mismatch (`eotBytes` in `.ordinary`), missing key (`euroBytes` in `cl100kRestriction`, `[0x78]` in `cl100kParent`). |
| `Silmaril.Formats.Bytes.slice?` + `.toList` | Copies the selected subrange through `List UInt8` into a fresh `Formats.Bytes` (`ByteArray`), then `.toList` allocates the lookup list. | Checks `start ≤ stop ≤ length` without clamping; returns `none` on out-of-range or reversed bounds before lookup. | `heBytes.slice? 0 (some 3)` and `heBytes.slice? 2 (some 1)` both return `none`. |
| `Ascii.Checked.Text.ofString?` / `ofBytes?` | `ofString?` wraps the existing `String` on success; `ofBytes?` decodes bytes into a `String`. | Validates strictly `< 0x80` on every character/byte; rejects non-ASCII **before** lookup. | `Text.ofString? "€" = none` and `Text.ofBytes? [0xE2, 0x82] = none`, even though `cl100kParent` contains both byte keys (`15406`, `16275`). |
| `Ascii.Checked.Text.toBytes` (`t.value.toList.map toByte`) | Allocates a `List Char` (`t.value.toList`) and maps it into a new `List UInt8`. | **None at call time** — `Text` already carries `isAscii`, and `Text.utf8_toString` certifies equality with UTF-8. | Valid ASCII that misses in the trie (`"world"`) or wrong namespace (`"<|endoftext|>"` in `.ordinary`) returns `none`. |

---

## Scope boundaries and missing follow-ons on `main`

These recipes use only APIs merged on `main` (including `#6863`, `#6864`, `#6867`, `#6870`,
`#6871`, `#6872`, `#6874`, `#6875`, `#6877`, `#6878`, `#6879`). The following capabilities are
**not** yet on `main` and are intentionally omitted rather than sketched with speculative syntax:

- **Executable BPE / maximal-munch byte tokenizer over `Vocabulary.Compiled`:** `Compiled.Parse`
  is relational; deterministic BPE merge-rank selection, pre-tokenization regexes, and special-token
  admission policy remain open ([parsers.md §6](../conventions/parsers.md#6-gaps-and-open-proposals),
  [standard-parsing-prelude.md §A](standard-parsing-prelude.md)).
- **Full-input combinator (`eoi` / `parseFull`) and `map`/`Monad` conveniences on `Grammar.Prefix`:**
  consumers currently check `obs.rest.isEmpty` explicitly (Recipe 2).
- **Document-level JSON path / projection or generated parser/CST projections:** no usable public
  path/projection API for JSON number CSTs or general `Ebnf.System` compilation has landed on
  `main` yet ([standard-parsing-prelude.md](standard-parsing-prelude.md)).
