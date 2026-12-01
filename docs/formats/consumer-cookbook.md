# Consumer Cookbook: Bytes, Ordered Prefix Parsing, JSON Number CSTs, and Typed Vocabularies

Task-oriented recipes with standalone, kernel-checked Lean 4 examples built strictly on merged
public headers.

This cookbook is **not** a replacement for the
[Silmaril Conventions handbook](../conventions/README.md) or the
[checked parsing index](parsing-index.md). Use the handbook for defaults, design rationale, and
cross-subsystem laws; use these recipes when you want a minimal, self-contained import list, a
copy-pasteable consumer pattern, and concrete positive/negative regressions.

| Handbook / reference page | Use it for |
| --- | --- |
| [Bytes, byte arrays, slices, and text boundaries](../conventions/bytes.md) | Choosing between `List UInt8`, `Formats.Bytes`, `KBytes`, `BytesLike`, `Utf8`, and `Ascii.Checked` |
| [Parsers, grammars, tokenizers, and canonical relationships](../conventions/parsers.md) | Choosing across recognizers, `Ebnf`, `ByteParse`, `Grammar.Prefix`, `JsonWire`, and `Vocabulary` |
| [Numbers, integers, and floating point](../conventions/numbers-and-floats.md) | Separating source spelling/CST, exact `ℚ`/`Decimal`, bounded integers, and IEEE 754 floats |
| [Checked parsing index](parsing-index.md) | Commutative diagrams connecting `Literal`, `Vocabulary`, `Grammar.Prefix`, and `JsonNumbers.Token` |
| [Checked ASCII and the tokenizer triangle](ascii-checked.md) | Checked 7-bit ASCII carrier and the Lisp tokenizer adapter |
| [Tiktoken vocabulary fixtures](../projects/tokenization/tiktoken-vocabulary.md) | Source audit, hashes, and exact scope of the `cl100k_base` / `o200k_base` slices |

---

## Which abstraction to pick

| Consumer task | Pick | Public header import(s) | Checked recipe |
| --- | --- | --- | --- |
| Compact runtime byte buffer with checked half-open slicing (no clamping) | `Formats.Bytes` | `Silmaril.Formats.Bytes` | [Recipe 1](#recipe-1-bytes-utf-8-vs-scalar-units-and-checked-ascii) |
| Strictly 7-bit ASCII characters/strings without silent truncation | `Ascii.Checked.{Char,Text}` + `Utf8` | `Silmaril.Formats.Ascii.Checked.Thms`, `Silmaril.Formats.Utf8.Thms` | [Recipe 1](#recipe-1-bytes-utf-8-vs-scalar-units-and-checked-ascii) |
| ASCII character classes usable as byte-prefix parsers or scalar regexes | `Grammar.Alphabet.AsciiClass` | `Silmaril.Formats.Grammar.Alphabet.Prefix.Thms` | [Recipe 1](#recipe-1-bytes-utf-8-vs-scalar-units-and-checked-ascii) |
| Ordered `Option` byte-prefix parser with remainder & exact byte split | `Grammar.Prefix.{Parser,Spec,observe}` | `Silmaril.Formats.Grammar.Prefix.Thms` | [Recipe 2](#recipe-2-ordered-byte-prefix-combinators) |
| Nondeterministic / all-results prefix parsing or unbiased CFG spec | `Tokenization.Parser` / `Grammar.Ebnf.Derives` | `Silmaril.Formats.Tokenization.MonadicThms`, `Silmaril.Formats.Grammar.Defs` | [Recipe 2](#recipe-2-ordered-byte-prefix-combinators) |
| Lossless RFC 8259 numeric lexeme CST + exact `ℚ` / unexpanded `Decimal` | `JsonNumbers.Token` | `Silmaril.Formats.JsonNumbers.Token.Thms`, `Silmaril.Formats.JsonNumbers.Thms` | [Recipe 3](#recipe-3-rfc-8259-json-number-token-cst) |
| Sparse/dense typed byte-trie vocabulary, namespace lookup, relational byte segmentation | `Tokenization.Vocabulary.{Compiled,Parse,densify,Tiktoken}` | `Silmaril.Formats.Tokenization.Vocabulary.{Tiktoken,Parse,Densify,Restriction}.Thms` | [Recipe 4](#recipe-4-typed-byte-trie-vocabularies-and-audited-tiktoken-subsets) |

For binary wire/section parsing with zero-copy `ByteArray` cursors and fixed-width integers
([#6878](https://github.com/hiloopai/silmaril-lean/pull/6878)), see
[`Silmaril.Parse.ByteParse.Thms`](../../Silmaril/Parse/ByteParse/Thms.lean) and
[`Silmaril.Parse.ByteParse.FixedInt.Thms`](../../Silmaril/Parse/ByteParse/FixedInt/Thms.lean)
(documented in [parsers.md](../conventions/parsers.md)).

---

## Relational acceptance vs. deterministic selection vs. source-byte preservation

Silmaril keeps three contracts explicit rather than conflating them:

| Interface | What the model accepts relationally | Which result is selected deterministically | What preserves source spelling / bytes (public theorem) |
| --- | --- | --- | --- |
| `Formats.Bytes` + `Utf8` + `Ascii.Checked` | `Utf8.IsWellFormed`, `Ascii.language` | `Bytes.slice?` returns the exact half-open slice or `none` (never clamps); `Ascii.Checked.{Char,Text}.of*` returns `some` iff every code `< 0x80` | `Bytes.slice?_eq_some_iff`, `Utf8.encode_eq_append`, `Ascii.Checked.Text.utf8_toString`, `Text.ofBytes?_eq_some_iff` |
| `Grammar.Prefix` vs. `Tokenization.Parser` / `Ebnf.Derives` | `Ebnf.Derives` accepts any valid derivation; `Tokenization.Parser` collects all ordered `(value, rest)` pairs; `Prefix.Spec` encodes ordered-choice prefix relations | `Prefix.orElse` retries the right branch only if the left fails, then commits to the first match (no backtracking across a later `bind`); `Prefix.many` repeats greedily and fails on zero progress | `Prefix.observe_iff` certifies `input = consumed ++ result.rest` and `result.stop = consumed.length`, rejecting fabricated remainders; `AsciiClass.observe_manyBytes_iff` preserves matched prefix and untouched suffix |
| `JsonNumbers.Token` | `JsonNumbers.rfc` (whole RFC 8259 number lexeme) and stricter profiles (`integerToken ≤ integralNumber ≤ rfc`) | `Token.parse?` consumes the entire byte list and returns the unique checked CST (`render_injective`) or `none` | `Token.render_parse` and `Token.parse_render` round-trip every byte (sign, leading/trailing zeros, exponent case/sign); `Token.denote_parse` computes exact `ℚ` (forgetting spelling distinctions such as `"1"` vs. `"1.0e0"` and `"0"` vs. `"-0"`); `Token.toDecimal` preserves exact decimal fields without expanding `10^e` |
| `Tokenization.Vocabulary` | `Compiled.Parse` admits **all** complete segmentations by nonempty `.ordinary` spellings (no BPE rank, longest-match, or special-token priority) | `Compiled.lookup?` / `lookupNat?` deterministically resolves one exact full byte key within a chosen namespace (`.ordinary` or `.special`); `Compiled.densify` deterministically maps sparse IDs to `0..n-1` in catalog row order | `Compiled.lookup?_eq_some_iff`, `Compiled.decode?_toDense`, `Compiled.parse_slice`, `locate_map`, and `Compiled.locate_toDense` preserve exact byte spellings and half-open byte intervals `[start, stop)` across row inclusion and densification |

---

## How to run the checked recipes

All four recipes live as standalone `module` files under `Silmaril/Formats/Cookbook/` (covered by
the `Silmaril.Formats.+` glob of the maintained `Silmaril` library target in `lakefile.toml`). Each
file imports only public headers, opens no hidden parent namespaces, and checks its positive and
negative regressions in the Lean kernel (`by decide +kernel` / `by decide` and direct proof terms).

Check all recipes together with warnings fatal:

```sh
lake build --wfail +Silmaril.Formats.Cookbook.Checks
```

Check any single recipe independently:

```sh
lake build --wfail +Silmaril.Formats.Cookbook.BytesAscii
lake build --wfail +Silmaril.Formats.Cookbook.OrderedPrefix
lake build --wfail +Silmaril.Formats.Cookbook.JsonNumberCst
lake build --wfail +Silmaril.Formats.Cookbook.TiktokenVocabulary
```

Run repository layout checks (no `axiom`, no `native_decide`, no cross-topic `Proofs`/`Raw`
imports, valid library globs):

```sh
bash scripts/check-layout.sh
```

> **Note on `#guard` vs. `by decide +kernel`:** Under Lean 4's `module` system, importing only a
> public `*.Thms` header supports kernel-checked `example ... := by decide +kernel` directly,
> whereas `#guard` or `#eval` requires adding `meta import ...Defs`. The recipes below stick to
> kernel-checked `example`s so every file depends strictly on public headers.

---

## Recipe 1: Bytes, UTF-8 vs. scalar units, and checked ASCII

**Checked module:** [`Silmaril/Formats/Cookbook/BytesAscii.lean`](../../Silmaril/Formats/Cookbook/BytesAscii.lean)

**Public imports:**

```lean
public import Silmaril.Formats.Bytes
public import Silmaril.Formats.Ascii.Checked.Thms
public import Silmaril.Formats.Utf8.Thms
public import Silmaril.Formats.Grammar.Alphabet.Prefix.Thms
```

**What the recipe demonstrates:**

- **Checked slicing (`Formats.Bytes.slice?`):** half-open `[start, stop)` slices succeed on valid
  bounds (`slice? 0 (some 3)`, `slice? 3 none`) and return `none` on out-of-range (`0..6`) or
  reversed (`4..2`) bounds instead of silently clamping. `Bytes.append_inj` recovers prefix/suffix
  equality once head lengths agree.
- **Byte count vs. Unicode scalar count (`Utf8`):** `"café"` has 4 `Char` scalars (`['c', 'a', 'f', 'é']`)
  and 5 UTF-8 bytes (`[0x63, 0x61, 0x66, 0xC3, 0xA9]`). Slicing to `[0, 4)` splits the 2-byte
  scalar `é` and causes `String.fromUTF8?` to return `none`. Splitting `Utf8.encode cs = a ++ b`
  lifts back to a scalar split only when both halves satisfy `Utf8.IsWellFormed`
  (`Utf8.encode_eq_append`).
- **Checked 7-bit ASCII (`Ascii.Checked.{Char,Text}`):** accepts `0x00..0x7F` (including NUL and
  DEL), proves UTF-8 byte coherence (`Text.utf8_toString`) and `Ascii.language` membership
  (`Text.bytes_mem_language`), and rejects multi-byte UTF-8 (`"café"`, `[0xC3, 0xA9]`), high bytes
  (`0x80`), out-of-range naturals (`128`), and `'Ł'` (`U+0141`, whose low byte would collide with
  `'A'` under a truncating `UInt8.ofNat c.toNat` cast).
- **ASCII character classes (`Grammar.Alphabet.digit`):** consumes maximal ASCII digit runs via
  `digit.oneOrMoreBytes`, stopping cleanly before `[0xC3, 0xA9]`, while rejecting `0x80` and
  fullwidth `'９'` in `digit.scalarRegex`.

---

## Recipe 2: Ordered byte-prefix combinators

**Checked module:** [`Silmaril/Formats/Cookbook/OrderedPrefix.lean`](../../Silmaril/Formats/Cookbook/OrderedPrefix.lean)

**Public imports:**

```lean
public import Silmaril.Formats.Grammar.Prefix.Thms
public import Silmaril.Formats.Grammar.Alphabet.Prefix.Thms
public import Silmaril.Formats.Grammar.Defs
public import Silmaril.Formats.Tokenization.MonadicThms
```

**What the recipe demonstrates:**

- **Compositional `Models` and exact byte splits (`observe_iff`):** pairs an executable prefix
  parser (`taggedPair`) with an independent `Spec`, proves `Models taggedPair taggedPairSpec` from
  `bind_models`, `orElse_models`, `literal_models`, `oneOf_models`, and `take_models`, and converts
  an `observe` hit into both the `Spec` relation and an exact split `input = consumed ++ obs.rest`
  at `obs.stop = consumed.length`.
- **Operational remainder vs. full-input parsing:** `observe` leaves trailing bytes in `obs.rest`
  (so `"k:98\n"` succeeds with `stop = 4`, `rest = [0x0A]`). Adding an explicit full-input check
  (`obs.rest.isEmpty`) accepts `"k:98"` and rejects `"k:98\n"`.
- **Deterministic ordered choice vs. relational / list-valued parsing:** on `"abc"` (`[0x61, 0x62, 0x63]`):
  - `orElse (literal "a") (fun () => literal "ab")` commits to `"a"` (remainder `"bc"`), so
    `bind ... (fun _ => literal "c")` returns `none`; reversing the branches (`"ab"` before `"a"`)
    succeeds.
  - Both list-valued `Tokenization.Parser` and relational `Ebnf.Derives` retain the longer
    alternative and accept `"abc"`.
- **Negative regressions:** bad separators and truncated payloads return `none`; `many (literal [])`
  returns `none` on zero progress; `observe` rejects a parser that fabricates a non-suffix
  remainder.

---

## Recipe 3: RFC 8259 JSON number-token CST

**Checked module:** [`Silmaril/Formats/Cookbook/JsonNumberCst.lean`](../../Silmaril/Formats/Cookbook/JsonNumberCst.lean)

**Public imports:**

```lean
public import Silmaril.Formats.JsonNumbers.Token.Thms
public import Silmaril.Formats.JsonNumbers.Thms
```

**What the recipe demonstrates:**

- **Lossless whole-token CST:** `Token.parse?` parses one entire RFC 8259 numeric lexeme (no
  surrounding whitespace or delimiters) and retains `negative`, `integer`, `fraction`, and
  `exponent` (`marker`, `sign`, and leading-zero `digits`). `Token.render_parse` recovers the
  original bytes verbatim (`"-0.50E+002"` renders back to `"-0.50E+002"`).
- **Raw CST spelling vs. exact rational meaning vs. unexpanded `Decimal`:**
  - `parse? "1" ≠ parse? "1.0e0"` and `parse? "0" ≠ parse? "-0"` as CSTs (`render_injective`),
    while `Token.denote_parse` identifies their exact `ℚ` values (`1` and `0`, respectively) and
    evaluates `"-0.50E+002"` to `-50`.
  - `Token.toDecimal` lowers `"1e99999999999999999999"` to `⟨false, 1, 99999999999999999999⟩`
    without expanding `10^e`, letting resource-bounded callers inspect exponent magnitude before
    calling `denote`.
- **Lexer bridge and numeric profile subsets:** `Token.parse_isSome_iff_decimal` bridges UTF-8
  characters to `JsonWire.Internal.decimal? .rfc8259`. `"1.0"` belongs to
  `JsonNumbers.integralNumber` (exact value `1`) but not `JsonNumbers.integerToken` (lexical
  integer syntax).
- **Negative regressions:** rejects empty input, surrounding whitespace (`" 1"`, `"1 "`),
  delimiters (`"1,"`, `"[1]"`), leading zeros (`"01"`, `"-00.5"`), leading `+` (`"+1"`), incomplete
  fractions/exponents (`".5"`, `"1."`, `"1e"`, `"1e+"`), fullwidth digits (`"１"`), and non-finite
  literals (`"NaN"`, `"Infinity"`, `"-Infinity"`).

---

## Recipe 4: Typed byte-trie vocabularies and audited tiktoken subsets

**Checked module:** [`Silmaril/Formats/Cookbook/TiktokenVocabulary.lean`](../../Silmaril/Formats/Cookbook/TiktokenVocabulary.lean)

**Public imports:**

```lean
public import Silmaril.Formats.Tokenization.Vocabulary.Tiktoken.Thms
public import Silmaril.Formats.Tokenization.Vocabulary.Parse.Thms
public import Silmaril.Formats.Tokenization.Vocabulary.Densify.Thms
public import Silmaril.Formats.Tokenization.Vocabulary.Restriction.Thms
```

**What the recipe demonstrates:**

- **Audited tiktoken slices (`cl100kParent`, `cl100kRestriction`, `o200kParent`):** exact full-key
  lookup separates `.ordinary` and `.special` namespaces while retaining original upstream sparse
  IDs (`"he"` → `383` in `cl100kParent` vs. `273` in `o200kParent`; `"<|endoftext|>"` → `100257` vs.
  `199999`). Shows typed ID round-trips via `create?`, `Catalog.Id.erase`, `lookupNat?_create?`,
  `decode?`, `decodeNat?_erase`, and `lookupBytesLike?` on `ByteArray`.
- **Explicit sparse vs. dense IDs (`Compiled.densify`):** reindexes the 7 sparse rows of
  `cl100kParent` (`[71, 383, 16275, 105, 15406, 100257, 100276]`) to dense positions `0..6`, with
  `toDenseNat?` / `fromDenseNat?` and typed `toDense` / `fromDense` preserving lookups, decodings,
  parses (`parse_toDense_iff`), and source spans (`locate_toDense`). Proves explicitly that
  `¬ cl100kParent.Included cl100kParent.densify`: densification is a renumbering, **not** a
  row-preserving inclusion.
- **Relational segmentation, sub-UTF-8 pieces, and explicit non-BPE scope boundary:**
  - The two bytes `[0xE2, 0x82]` (ID `16275`) and `[0xAC]` (ID `105`) each fail standalone
    `String.fromUTF8?`, yet concatenate to `"€"`. Their 2-piece segmentation is accepted by
    `cl100kRestriction.Parse`, embedded into `cl100kParent.Parse` via
    `Compiled.parse_embed cl100kRestriction_included`, and transported to `cl100kParent.densify`
    while `locate` and `Compiled.parse_slice` preserve exact half-open byte intervals `[4, 6)` and
    `[6, 7)`.
  - Crucially, `cl100kParent.Parse` **simultaneously** accepts the 1-piece segmentation
    `[⟨15406, utf8 "€"⟩]` and the 2-piece segmentation `[⟨16275, [0xE2, 0x82]⟩, ⟨105, [0xAC]⟩]` of
    the same bytes. `cl100kParent` / `o200kParent` are 7-row audited finite slices of tiktoken
    0.12.0, and `Compiled.Parse` is purely relational: **tiktoken pre-tokenization, BPE merge ranks,
    and special-token admission policy are outside this model**, and nothing here claims full
    tiktoken BPE equivalence.
- **Failures and misses:**
  - Namespace misses (`cl100kParent.lookupNat? .ordinary (utf8 "<|endoftext|>") = none`,
    `cl100kParent.decodeNat? .ordinary 100257 = none`,
    `cl100kParent.lookupNat? .special (utf8 "he") = none`).
  - Missing keys (`cl100kRestriction.lookupNat? .ordinary (utf8 "€") = none`,
    `cl100kParent.lookupNat? .ordinary (utf8 "world") = none`).
  - Absent sparse IDs and out-of-range dense indices (`cl100kRestriction.create? 15406 = none`,
    `cl100kParent.toDenseNat? 999 = none`, `cl100kParent.fromDenseNat? 7 = none`).
  - Duplicate IDs or duplicate spellings in the same namespace rejected by `Compiled.ofRows?`.

---

## Scope boundaries and missing follow-ons on `main`

The recipes above use only APIs merged on `main` (including ordered byte-prefix combinators
[#6863](https://github.com/hiloopai/silmaril-lean/pull/6863), RFC 8259 number-token CSTs
[#6864](https://github.com/hiloopai/silmaril-lean/pull/6864), typed byte-trie vocabularies
[#6867](https://github.com/hiloopai/silmaril-lean/pull/6867), checked ASCII alphabets
[#6870](https://github.com/hiloopai/silmaril-lean/pull/6870) and prefix/regex bridges
[#6879](https://github.com/hiloopai/silmaril-lean/pull/6879), audited tiktoken slices
[#6871](https://github.com/hiloopai/silmaril-lean/pull/6871), vocabulary densification
[#6874](https://github.com/hiloopai/silmaril-lean/pull/6874), checked parsing index
[#6875](https://github.com/hiloopai/silmaril-lean/pull/6875), vocabulary restriction lattices
[#6877](https://github.com/hiloopai/silmaril-lean/pull/6877), and fixed-width integer byte parsers
[#6878](https://github.com/hiloopai/silmaril-lean/pull/6878)).

The following capabilities are **not** yet on `main` and are intentionally omitted from runnable
recipes rather than sketched with speculative syntax:

- **Executable BPE / maximal-munch byte tokenizer over `Vocabulary.Compiled`:** `Compiled.Parse`
  is relational; deterministic BPE merge-rank selection, pre-tokenization regexes, and special-token
  admission policy remain open (tracked in [parsers.md §6](../conventions/parsers.md#6-gaps-and-open-proposals)
  and [standard-parsing-prelude.md §A](standard-parsing-prelude.md)).
- **`Silmaril.BytesLike` instances for `Formats.Bytes` and `Ascii.Checked.Text`:** today
  `Compiled.lookupBytesLike?` accepts `List UInt8`, `ByteArray`, and `{t : KBytes // t.wf = true}`,
  so consumers holding `Formats.Bytes` or `Ascii.Checked.Text` convert via `.toList` / `.toBytes`
  first.
- **Full-input combinator (`eoi` / `parseFull`) and `Monad`/`OrElse` conveniences on `Grammar.Prefix`:**
  consumers currently check `obs.rest.isEmpty` explicitly as shown in Recipe 2.
- **Document-level JSON path / projection or generated parser/CST projections:** no usable public
  path/projection API for JSON number CSTs or general `Ebnf.System` compilation has landed on
  `main` yet (tracked in [standard-parsing-prelude.md](standard-parsing-prelude.md)).
