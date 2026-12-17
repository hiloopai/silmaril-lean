# Text decoders: characters, strings and bytes

`Silmaril.Formats.TextDecoder` collects the definitions shared by character,
string and byte-to-text decoders. It covers the categories of decoders with
their renamings, the graph-extension order with its lattices, and coverage
predicates. Import a topic's `Thms` header for its laws. Import
[`Silmaril.Formats.TextDecoder.Examples`](../../Silmaril/Formats/TextDecoder/Examples.lean)
for everything plus regression examples. For a tutorial across the Unicode, alphabet and
legacy charset families, see the [text-encoding guide](text/encoding.md).

| module | contents |
|--------|----------|
| [`Partial`](../../Silmaril/Formats/TextDecoder/Partial/Defs.lean) | `PDec σ α` (partial decoders ordered by graph extension), `graph`, `restrict`, `covered`, `reps`, `UniqueRep`, `InjOnDom` |
| [`Char`](../../Silmaril/Formats/TextDecoder/Char/Defs.lean) | `Decoder τ` with renamings; `CharDecoder`, `InjCharDecoder`, `PCharDecoder`, `LaxCharDecoder`, `FixedDecoder`, `WidthDecoder` and the functors between them |
| [`Coverage`](../../Silmaril/Formats/TextDecoder/Coverage/Defs.lean) | `codes`, `CoversNul`, `CoversText`, `CoversCodeRange`, `CoversAllChars`, density predicates on `Set ℕ` |
| [`Instances`](../../Silmaril/Formats/TextDecoder/Instances/Defs.lean) | `natChar`, `uint8Latin1`, `uint16Char`, `uint32Char`, `bitVecChar n`, `ascii7`, `utf8Codeword`, `singletonToken`, `nulAlias`, and renamings between them |
| [`String`](../../Silmaril/Formats/TextDecoder/String/Defs.lean) | decoders into any target monoid (`String`, `ByteString`), `ListDecoder`, `MonDecoder`, the homomorphism subcategories, and `concat` |
| [`Pipeline`](../../Silmaril/Formats/TextDecoder/Pipeline/Defs.lean) | `charsToText`, `charsToUtf8`, `concatOpt`, `partialCharsToText` |
| [`Subcategory`](../../Silmaril/Formats/TextDecoder/Subcategory/Defs.lean) | `ObjectProperty`s on `PCharDecoder`: `IsTotalP`, `IsInjOnSuccess`, `HasSrc`, `HasSrcIso`, `IsWidthImage` |
| [`Bytes`](../../Silmaril/Formats/TextDecoder/Bytes/Defs.lean) | `ByteTextDecoder = List UInt8 → Option String`, `asciiDec`, `utf8Dec`, `utf16Dec`, `latin1Dec`, adapters for `Formats.Bytes` and `ByteArray` |

## Conventions

- **Deterministic** means one input has at most one value. This is
  `EncRel.Functional`, and a relation has it exactly when it is the graph of a
  decoder. **Uniquely representing** (`InjOnDom`) means one value has at most
  one input. This is `EncRel.Deterministic`, the encoder-side notion in
  `Silmaril.Encoding`.
- **Renamings.** A morphism `X ⟶ Y` of decoders is a map of source alphabets
  `r` with `Y.dec ∘ r = X.dec`. For partial decoders, strict renamings preserve
  both successes and rejections. Lax renamings (`LaxDecoder`) preserve only
  successes.
- **Extension order.** `d ≤ e` in `PDec σ α` means that `e` decodes every input
  `d` decodes, to the same value. Its restrictions `Set.Iic d` form a complete
  lattice that is order-isomorphic to the subsets of `dom d`.
- **Intervals.** Density predicates are inclusions of Mathlib intervals:
  `DenseBelow S N` is `Set.Iio N ⊆ S` (half-open), `DenseBelowExceptZero` uses
  `Set.Ioo 0 N`, `DenseOnIcc` uses `Set.Icc lo hi` (closed), and `HasRun S len`
  asks for some `Set.Ico lo (lo + len)`. `CoversCodeRange d lo hi` requires
  every Unicode scalar value in `[lo, hi]` to be covered. Surrogate code points
  are not `Char`s, so it never requires them.

## Inclusions between the categories

```
InjCharDecoder ──ι──▶ CharDecoder ──post some──▶ PCharDecoder ──strictToLax──▶ LaxCharDecoder
                                       ▲    ▲                          ▲
              FixedDecoder α (induced) ┘    └ WidthDecoderCat (induced) │
                                              PDec α Char ──extToLax────┘
```

| functor | faithful | full | notes |
|---------|----------|------|-------|
| `ι` (injective ⊂ total) | yes | yes | hom-sets into an injective decoder have at most one element |
| `totalToPartial` | yes | yes | injective on objects; no morphism from a decoder that rejects an input to a total one |
| `strictToLax` | yes | **no** | `asciiByte` extends Latin-1 laxly but has no strict renaming into it |
| induced (fixed alphabet or width) | yes | yes | specializations; e.g. the shift `natChar ⟶ nulAlias` on `ℕ` |
| `extToLax` | yes | **no** | the extension order only uses identity renamings |

## Concatenation

`concat d l = (l.map d).prod`. `concatFunctor : Decoder τ ⥤ ListDecoder τ`
keeps the source alphabet and sends a renaming to itself. Its image lies in
the homomorphism subcategory. `freeMonoidFunctor : ListDecoder τ ⥤ MonDecoder τ`
sends a renaming `r` to `FreeMonoid.map r`, and the composite sends `d` to
`FreeMonoid.lift d`.

Concatenation does **not** preserve injectivity. `abCode = ["a", "b", "ab"]` is
injective, but `concat abCode [0, 1] = concat abCode [2]`; `abBytes` gives the
same counterexample over byte strings. Concatenation is injective when every
codeword is non-empty and the code is prefix-free. This includes injective
fixed-length codes, such as injective character decoders.

## End-to-end pipelines

`charsToText : CharDecoder ⥤ ListHomDecoder String` sends each character to a
one-character string and concatenates, so a sequence decodes to
`String.ofList (l.map X.dec)`. `charsToUtf8 : CharDecoder ⥤ ListHomDecoder ByteString`
uses the UTF-8 bytes of each character instead, and its output is the UTF-8
encoding of that text. For partial decoders,
`partialCharsToText : PCharDecoder ⥤ ListDecoder (Option String)` returns
`none` exactly when some symbol is rejected, and it agrees with `charsToText`
on total decoders. It is a functor for strict renamings only. A lax renaming
can turn a rejected symbol into an accepted one, which only gives graph
extension (`concatOpt_extends_of_lax`); `concatOpt_lax_not_natural` shows that
equality fails.

## One ambient category for the inclusion lattice

The decoder kinds are `ObjectProperty`s of `PCharDecoder`, so they live in
Mathlib's complete lattice of object properties. Each has a full and faithful
full-subcategory inclusion, and so does each `ιOfLE`.

- `IsTotalP` is exactly the image of `totalToPartial`. `IsTotalP ⊓ IsInjOnSuccess`
  receives `InjCharDecoder` through a full and faithful lift.
- `IsWidthImage` is `∃ n, HasSrc (BitVec n)`.
- Strict and incomparable pairs, with witnesses:
  `IsTotalP ⊓ IsInjOnSuccess < IsTotalP`; `IsTotalP` and `IsInjOnSuccess` are
  incomparable; `IsTotalP < IsTotalP ⊔ HasSrc ℕ`.
- Latin-1 lies in `IsTotalP ⊓ IsInjOnSuccess ⊓ HasSrc UInt8`.

The named kinds are not claimed to be closed under `⊓`/`⊔`. `IsTotalP`,
`IsInjOnSuccess` and `HasSrcIso α` are closed under isomorphisms. For
`HasSrc α` and `IsWidthImage`, closure would need equality of equivalent
types, which Lean neither proves nor refutes, so no claim is made.

## The lattice of byte-to-text decoders

- `asciiDec < utf8Dec` and `asciiDec ≤ latin1Dec`, so ASCII is an element of the
  complete lattice of restrictions of UTF-8 (`asciiBelowUtf8`).
- `latin1Dec` is total and therefore maximal. More generally, a decoder is
  maximal exactly when it is total.
- `ByteTextRel = EncRel (List UInt8) String` is a complete lattice of
  relations, and `graphEmb` embeds decoders into it as the functional
  relations.
- The global deterministic join fails. UTF-8 decodes `[0xC3, 0xA9]` to `"é"`
  and Latin-1 decodes it to `"Ã©"`. The two decoders have no common extension,
  and the join of their graphs is not functional. Compatible decoders do have
  a least common extension, `orElse`.

## Known gaps

- `Decoder τ` is the slice category over `τ`. No equivalence with Mathlib's
  `Over τ` is proved yet; morphisms in `Type` are wrapped in the pinned Mathlib.
- `asciiDec` is not yet proved to equal the meet of `utf8Dec` and `latin1Dec`.
- Whole-string transformations such as Punycode
  (`Silmaril.Encoding.Punycode`) are string decoders, not character decoders.
  They are not catalogued here.
- Concrete alphabets are catalogued in [the alphabet catalog](alphabets.md), each as
  an `InjCharDecoder` or `InjDecoder String` with coverage witnesses and renamings.
  These cover radix digits, Latin, CLDR exemplars, kana, abjads, IPA, extIPA and VoQS.
