# Text encodings: a guide

This guide shows how Silmaril's text-encoding modules fit together: what a decoder is, how
decoders are compared, when concatenating codewords is safe, and which encodings are covered
with which kind of evidence. Each family has its own reference page with full tables and
sources:

| Page | Family | Lean namespace |
| --- | --- | --- |
| [Text decoders](../text-decoders.md) | categories, orders and lattices of decoders; ASCII, UTF-8, UTF-16, Latin-1 | `Silmaril.Formats.TextDecoder` |
| [Unicode encodings](../unicode-encodings.md) | code points, UTF-8/16/32, WTF-8/16, BOM schemes, compact strings, Punycode | `Silmaril.Formats.Unicode` |
| [Alphabet catalog](../alphabets.md) | ordered and graphemic alphabets: Latin, radix digits, CLDR exemplars, kana, abjads, IPA | `Silmaril.Formats.Alphabets` |
| [Legacy charsets](../../projects/charsets.md) | ISO/IEC 8859, windows-1252, EBCDIC, UTF-EBCDIC, Shift_JIS | `Silmaril.Formats.Charsets` |

> **Status.** Everything described here is on `main`: the foundation
> ([#9723](https://github.com/hiloopai/silmaril-lean/pull/9723)), Unicode
> ([#9743](https://github.com/hiloopai/silmaril-lean/pull/9743)) and its decoder adapters
> ([#9793](https://github.com/hiloopai/silmaril-lean/pull/9793)), the alphabet catalog
> ([#9762](https://github.com/hiloopai/silmaril-lean/pull/9762)) and the legacy charsets with their
> decoder bridges ([#9764](https://github.com/hiloopai/silmaril-lean/pull/9764)). PR numbers below
> say where a result came from.

## Contents

1. [Quick start](#quick-start)
2. [Decoders point from codes to text](#decoders-point-from-codes-to-text)
3. [Numbers, widths and byte formats](#numbers-widths-and-byte-formats)
4. [Comparing decoders: renamings and extension](#comparing-decoders-renamings-and-extension)
5. [Concatenation](#concatenation)
6. [Coverage: ranges, density, NUL and uniqueness](#coverage-ranges-density-nul-and-uniqueness)
7. [Feature and variant matrix](#feature-and-variant-matrix)
8. [What the evidence is](#what-the-evidence-is)
9. [Residual gaps](#residual-gaps)
10. [Checking](#checking)

## Quick start

Import the `Thms` header of each topic you use. The `Defs` header has the definitions only.

| To use | Import | PR |
| --- | --- | --- |
| partial decoders, `PDec`, `Extends`, `graph`, `covered`, `InjOnDom` | `Silmaril.Formats.TextDecoder.Partial.Thms` | #9723 |
| `Decoder τ`, `CharDecoder`, `PCharDecoder`, `LaxCharDecoder`, renamings | `Silmaril.Formats.TextDecoder.Char.Thms` | #9723 |
| `codes`, `CoversNul`, `CoversCodeRange`, `DenseBelow`, … | `Silmaril.Formats.TextDecoder.Coverage.Thms` | #9723 |
| `natChar`, `uint8Latin1`, `asciiByte`, `utf8Codeword`, `nulAlias`, … | `Silmaril.Formats.TextDecoder.Instances.Thms` | #9723 |
| `concat`, `ListDecoder`, `MonDecoder`, `abCode` | `Silmaril.Formats.TextDecoder.String.Thms` | #9723 |
| `charsToText`, `charsToUtf8`, `concatOpt`, `partialCharsToText` | `Silmaril.Formats.TextDecoder.Pipeline.Thms` | #9723 |
| `ByteTextDecoder`, `asciiDec`, `utf8Dec`, `utf16Dec`, `latin1Dec` | `Silmaril.Formats.TextDecoder.Bytes.Thms` | #9723 |
| the whole foundation, with regressions | `Silmaril.Formats.TextDecoder.Examples` | #9723 |
| `CodePoint`, `UTF8`, `UTF16`, `UTF32`, `WTF8`, `CompactString` | `Silmaril.Formats.Unicode.<Topic>.Thms` | #9743 |
| `Decoders.utf8StrictDec`, `utf16SchemeDec`, `wtf8LossyDec`, … | `Silmaril.Formats.Unicode.TextDecoder.Thms` | #9793 |
| `Ordered`, `Graphemic` and the tables | `Silmaril.Formats.Alphabets.<Topic>.Thms` | #9762 |
| `Iso8859`, `Windows1252`, `Ebcdic`, `UtfEbcdic`, `ShiftJis` | `Silmaril.Formats.Charsets.<Topic>.Thms` | #9764 |
| charsets as decoders: `SingleByte.toByteTextDecoder`, `toPCharDecoder`, `iso8859_1_eq_latin1Dec`, … | `Silmaril.Formats.Charsets.TextDecoder.Thms` | #9764 |

A first session, from bytes to text and back to the order between decoders:

```lean
module

public import Silmaril.Formats.TextDecoder.Bytes.Thms
public import Silmaril.Formats.TextDecoder.Instances.Thms

open Silmaril.Formats.TextDecoder CategoryTheory

-- A byte-to-text decoder is `List UInt8 → Option String`.
example : utf8Dec [0x48, 0xC3, 0xA9] = some "Hé" := by decide
example : latin1Dec [0x48, 0xC3, 0xA9] = some "HÃ©" := by decide
example : utf8Dec [0xFF] = none := utf8Dec_reject
example : asciiDec [0xC3, 0xA9] = none := asciiDec_reject

-- Graph extension: ASCII is a restriction of UTF-8 and of Latin-1.
example : PDec.of asciiDec < PDec.of utf8Dec := asciiDec_lt_utf8Dec
example : PDec.of asciiDec ≤ PDec.of latin1Dec := asciiDec_le_latin1Dec
example : IsMax (PDec.of latin1Dec) := isMax_latin1Dec

-- No deterministic join: the two readings of `C3 A9` conflict.
example : ¬ ∃ u : ByteTextOrder, PDec.of utf8Dec ≤ u ∧ PDec.of latin1Dec ≤ u :=
  no_common_extension_utf8_latin1
example : ¬ (graph utf8Dec ⊔ graph latin1Dec).Functional :=
  not_functional_sup_utf8_latin1
```

The other families use the same shapes:

```lean
public import Silmaril.Formats.Unicode.TextDecoder.Thms     -- #9743, #9793
public import Silmaril.Formats.Alphabets.Latin.Thms         -- #9762
public import Silmaril.Formats.Alphabets.Semitic.Thms       -- #9762
public import Silmaril.Formats.Charsets.TextDecoder.Thms    -- #9764

open Silmaril.Formats.TextDecoder

-- Unicode: the foundation's UTF-8 decoder is strict UTF-8; lossy WTF-8 extends it.
open Silmaril.Formats.Unicode in
example : utf8Dec = Decoders.utf8StrictDec := Decoders.utf8Dec_eq_utf8StrictDec
open Silmaril.Formats.Unicode in
example : PDec.of utf8Dec ≤ PDec.of Decoders.wtf8LossyDec := Decoders.utf8Dec_le_wtf8LossyDec

-- Alphabets are character decoders with coverage witnesses.
open Silmaril.Formats.Alphabets in
example : CoversText Latin.hexUpper.toPChar.dec "C0FFEE" :=
  (Latin.hexUpper.coversText_iff).mpr (by decide +kernel)
open Silmaril.Formats.Alphabets in
example : ¬ CoversNul Hebrew.withFinals.toPChar.dec := by
  rw [Hebrew.withFinals.coversNul_iff]; decide +kernel

-- Legacy charsets are byte-to-text decoders in the same order.
open Silmaril.Formats.Charsets in
example : (Iso8859.table .p1).toByteTextDecoder = latin1Dec := iso8859_1_eq_latin1Dec
open Silmaril.Formats.Charsets in
example : PDec.of asciiDec ≤ PDec.of Windows1252.microsoft.toByteTextDecoder :=
  asciiDec_le_windows1252_microsoft
open Silmaril.Formats.Charsets in
example : ¬ PDec.of asciiDec ≤ PDec.of (Ebcdic.table .ibm037).toByteTextDecoder :=
  not_asciiDec_le_ibm037
open Silmaril.Formats.Charsets in
example : Iso8859.decode .p15 [0xA4] = some "€" ∧ Iso8859.decode .p1 [0xA4] = some "¤" := by
  decide +kernel
```

## Decoders point from codes to text

Everything here is stated in the **decoding direction**: from a code (a byte, a code unit, a
digit index, a byte string) to text. A decoder with values in `τ` is a source alphabet `X.Src`
with a function `X.dec : X.Src → τ` (`Decoder τ`).

| Shape | Lean | Meaning |
| --- | --- | --- |
| total character decoder | `CharDecoder = Decoder Char` | every symbol is a character (`latin1CharDec`, an alphabet `Fin n → Char`) |
| injective character decoder | `InjCharDecoder` | distinct symbols are distinct characters (`latin1Inj`, `ascii7Inj`, `Ordered.toInj`) |
| partial character decoder | `PCharDecoder = Decoder (Option Char)` | `none` rejects a symbol (`natCharDec`, `uint16CharDec`, `utf8CodewordDec`) |
| string decoder | `StrDecoder = Decoder String` | a symbol spells a string, possibly several characters (`abCode`, `Graphemic.toStrDecoder`) |
| partial decoder as a function | `σ → Option α`, ordered as `PDec σ α` | the order of [extension](#extension-partial-deterministic-and-relational) |
| byte-to-text decoder | `ByteTextDecoder = List UInt8 → Option String` | a whole byte string to a whole text (`utf8Dec`, `latin1Dec`, `Iso8859.decode p`) |

Encoders are the per-family functions in the other direction (`UTF8.encodeChars`,
`SingleByte.encode`, `Ordered.encode`). The orders and categories in this guide are defined on
decoders. An encoder enters only through round-trip theorems, such as
`utf8Codeword_encode : utf8Codeword (String.utf8EncodeChar c) = some c` or the Unicode
`_eq_some_iff` theorems, each of which says the decoder succeeds exactly on encodings.

**Values are Unicode scalar values.** Lean's `Char` is a scalar value: below `U+D800` or in
`U+E000..U+10FFFF`. A lone surrogate is not a `Char`, so no `Char` or `String` decoder can return
one. `natChar 0xD800 = none`, and `CoversCodeRange` never asks for surrogates. Fidelity for
potentially ill-formed UTF-16 (JavaScript strings, Windows file names) needs the Unicode
family's `CodePoint` (any number below `0x110000`), WTF-8 and WTF-16. Their scalar views are
named separately: `toScalars?` fails on a surrogate, and `toScalarsLossy` replaces it with
`U+FFFD` and is not injective.

## Numbers, widths and byte formats

Every character decoder can be compared with the code-point decoder `natChar : ℕ → Option Char`,
which accepts exactly the scalar values. The relations are renamings of *inputs that decode to
the same character*. They do not say that two encodings use the same bytes.

- **Fixed-width units.** `uint8Latin1`, `uint16Char`, `uint32Char` and `bitVecChar n` read one
  unsigned unit as a code point. Widening is a renaming: `uint16ToUInt32`, `latin1ToUInt32`,
  `uint32ToNat`, and `width8To21`, which zero-extends with `BitVec.setWidth`
  (`bitVecChar_setWidth`). Narrowing is not: `uint16Char` misses every supplementary character.
- **UTF codewords.** Strict UTF-8, UTF-16 and UTF-32 codewords rename to and from `natCharDec`
  (`utf8CodewordToNat`, `natToUtf8Codeword`, `utf16CodewordToNat`, `natToUtf16Codeword`,
  `natToUInt32`, `uint32ToNat`). Outside the valid inputs these send rejected inputs to rejected
  inputs, such as an encoded surrogate or the sentinel `0x110000`. Restricted to the valid inputs
  they are isomorphisms of injective decoders (`utf8ScalarIso`, `utf16ScalarIso`,
  `utf32ScalarIso`, all with `scalarInj`). So the three forms decode exactly the same characters,
  one codeword each.
- **Widths differ, and the width is chosen by value.** A code point is 1–4 UTF-8 bytes
  (`UTF8.encodeNat`, Table 3-6), 1–2 UTF-16 code units, or one UTF-32 unit. Byte order is a
  separate renaming (`utf16UnitsToBytes e`, `utf32UnitToBytes e`).
- **UTF-8 is not a varint.** UTF-8 and unsigned LEB128
  (`Silmaril.Formats.Binary.CanonicalULEB128`) are both prefix codes for numbers, but in different
  formats. In UTF-8 the lead byte announces the length, continuation bytes are `80..BF`, values
  stop at `0x10FFFF` and overlong forms are ill-formed. In LEB128 every byte carries a "more
  follows" bit, the low 7-bit group comes first, and values go up to 64 bits. `0x80` is `C2 80` in
  UTF-8 and `80 01` in ULEB128. No theorem relates the two codecs; the only bridge between UTF
  codewords and numbers is through `natChar`, as above.

```lean
public import Silmaril.Formats.Unicode.TextDecoder.Thms
public import Silmaril.Formats.Binary.CanonicalULEB128.Defs

open Silmaril.Formats.TextDecoder CategoryTheory

-- Same characters, one codeword each: an isomorphism on the valid inputs.
open Silmaril.Formats.Unicode in
example : Decoders.utf8WordInj ≅ Decoders.scalarInj := Decoders.utf8ScalarIso
-- Widening a unit is a renaming.
example : uint16CharDec ⟶ uint32CharDec := uint16ToUInt32
-- Different byte formats for the same number.
open Silmaril.Formats.Unicode in
example : UTF8.encodeNat 0x80 = [0xC2, 0x80] := by decide +kernel
open Silmaril.Formats.Binary in
example : (CanonicalULEB128.encode 0x80).toList = [0x80, 0x01] := by decide +kernel
```

## Comparing decoders: renamings and extension

There are three ways to compare decoders. They differ in what may change.

### Renamings (morphisms)

A morphism `f : X ⟶ Y` in `Decoder τ` is a map of source alphabets `f.ren : X.Src → Y.Src`
with `Y.dec (f.ren a) = X.dec a`. The arrow follows the symbol map. `X ⟶ Y` exhibits `X` as a
re-indexed part of `Y`, so `X.values ⊆ Y.values` (`Decoder.values_mono`), and a morphism exists
exactly when the values are included (`Decoder.nonempty_hom_iff`). If `Y` is injective there is
at most one morphism into it (`subsingleton_hom`).

Examples: `ascii7ToLatin1 : ascii7Inj ⟶ latin1Inj`, the widening chain
`latin1ToUInt32 ≫ uint32ToNat`, and the alphabet inclusions
`binary ⟶ octal ⟶ decimal ⟶ hexUpper` (#9762). No renaming `hexLower ⟶ hexUpper` exists
(`isEmpty_hexLower_hexUpper`), because their values differ.

The legacy charsets (#9764) add isomorphisms. Each of the 11 core EBCDIC pages is isomorphic to
Latin-1 as a partial character decoder, by a byte permutation (`Ebcdic.latin1CharIso`), so any
two are isomorphic (`Ebcdic.coreIso`). The same isomorphisms exist in the fixed-alphabet
category on `UInt8` (`SingleByte.latin1RenamingFixedIso`). At the other end, every partial
character decoder renames strictly into `natCharDec` (`toNatChar`): a decoded symbol goes to its
code point, a rejected one to `0x110000`, which `natChar` rejects. `UtfEbcdic.toNatChar` and
`ShiftJis.toNatChar` are instances.

The Unicode adapters (#9793) add renamings in both directions between `natCharDec` and the
codeword decoders (`utf8CodewordToNat`, `natToUtf8Codeword`, `natToUtf16Codeword`,
`natToUInt32`). To stay strict, they send rejected inputs to rejected inputs, for example an
encoded surrogate or the sentinel `0x110000`. Restricting a partial decoder to the inputs it
accepts gives a total decoder (`domDec`), and this is functorial (`domFunctor : PCharDecoder ⥤
CharDecoder`). WTF-16 and WTF-8 give a clean strict/lax example: `wtf16ToWtf8` is a strict
renaming, but the reverse exists only laxly (`wtf8ToWtf16Lax`), because `wtf16Dec` is total and
`wtf8Dec` rejects `[0xFF]` (`isEmpty_wtf8Dec_hom_wtf16Dec`).

### Strict and lax renamings for partial decoders

For partial decoders, `τ = Option Char`, the equation `Y.dec ∘ r = X.dec` also holds for
rejections. This is a **strict** renaming: an input `X` rejects must go to an input `Y` rejects.
A **lax** renaming (`LaxDecoder`, `LaxCharDecoder`) preserves only successes,
`X.dec a = some c → Y.dec (r a) = some c`. A rejected input may go anywhere.

| | strict (`PCharDecoder`) | lax (`LaxCharDecoder`) |
| --- | --- | --- |
| preserves successes | yes | yes |
| preserves rejections | yes | no |
| `asciiByte` into Latin-1 by `id` | **no morphism** (`isEmpty_asciiByte_hom_latin1`) | `asciiToLatin1Lax` |
| total decoder as a target | only from total decoders (`isEmpty_hom_of_reject`) | from anything with included values |
| `partialCharsToText` is natural | yes (`partialCharsToText_map_ren`) | no: only graph extension (`concatOpt_extends_of_lax`, `concatOpt_lax_not_natural`) |

`strictToLax` is faithful but not full (`not_full_strictToLax`). Use strict renamings when
rejection is part of the specification, for example when an ill-formed byte must fail the
whole text. Use lax renamings when only accepted inputs matter.

### Extension: partial, deterministic and relational

For decoders with the same inputs `σ`, `PDec σ α` orders `σ → Option α` by **graph extension**:
`d ≤ e` (`Extends d e`) when `e` decodes every input `d` decodes, to the same value. Partial
decoders are also deterministic: one input has at most one value.

| Level | Object | Structure | Lean |
| --- | --- | --- | --- |
| below one decoder `d` | restrictions of `d` | complete lattice, isomorphic to the subsets of `dom d` | `Set.Iic d`, `iicEquivDom` |
| all partial decoders | deterministic decoders | partial order with bottom. Meets exist (for values with decidable equality). Joins exist exactly for compatible pairs. Total decoders are maximal. | `meet_isGLB`, `orElse_isLUB`, `not_exists_ub_of_conflict`, `isMax_of_isTotal` |
| all relations | `EncRel σ α` | complete lattice. `graph` embeds decoders as the functional relations | `graphEmb`, `functional_iff_exists_graph` |

The worked byte-to-string example:

```
          ByteTextRel = EncRel (List UInt8) String     (complete lattice of relations)
                     ▲ graphEmb: functional relations only
   PDec.of utf8Dec          PDec.of latin1Dec           (no common upper bound)
          ▲  <                    ▲  ≤
          └──── PDec.of asciiDec ─┘                      (asciiBelowUtf8 : Set.Iic (PDec.of utf8Dec))
```

- `asciiDec < utf8Dec` and `asciiDec ≤ latin1Dec`.
- UTF-8 reads `C3 A9` as `"é"` (`utf8Dec_conflict`) and Latin-1 reads it as `"Ã©"`
  (`latin1Dec_conflict`). So no deterministic decoder extends both
  (`no_common_extension_utf8_latin1`). Their join as relations exists, but it is not functional
  (`not_functional_sup_utf8_latin1`): it relates `C3 A9` to both texts.
- `latin1Dec` is total, hence maximal. `utf8Dec` is not total (`not_isTotal_utf8Dec`).
- With #9793: `utf8Dec ≤ wtf8LossyDec`, `wtf8StrictDec = utf8StrictDec = utf8Dec`.
- Legacy charsets (#9764): ISO 8859-1 *is* `latin1Dec` (`iso8859_1_eq_latin1Dec`). `asciiDec` lies
  below every ISO 8859 part, both windows-1252 profiles and the `windows31j` and `whatwg`
  Shift_JIS profiles (`asciiDec_le_iso8859`, `asciiDec_le_windows1252_microsoft`,
  `asciiDec_le_windows1252_whatwg`, `asciiDec_le_shiftJis`). It is *not* below the `jisX0208`
  profile, where `5C` is `¥` (`not_asciiDec_le_shiftJis_jisX0208`), or below IBM037, where `41`
  is not `A` (`not_asciiDec_le_ibm037`). Every EBCDIC page and WHATWG windows-1252 is total, hence
  maximal (`isMax_ebcdic`, `isMax_windows1252_whatwg`). Two maximal decoders that
  differ on some input have no common extension: Latin-1 and WHATWG windows-1252, for example,
  read `80` as `U+0080` and `€`.

**Deterministic and uniquely representing are different.** *Deterministic* (`EncRel.Functional`)
means one input has at most one value, and every `σ → Option α` has it. *Uniquely representing*
(`InjOnDom`, `UniqueRep d a`; `EncRel.Deterministic` in `Silmaril.Encoding`) means one value has
at most one input, which is the encoder-side property. `utf8Dec` and `latin1Dec` have both
(`injOnDom_utf8Dec`, `injOnDom_latin1Dec`), and so does every single-byte legacy charset
(`injOnDom_iso8859`, `injOnDom_windows1252_microsoft`, `injOnDom_windows1252_whatwg`,
`injOnDom_ebcdic`). `nulAlias` and `wtf8LossyDec` are deterministic but
not uniquely representing: `wtf8LossyDec` reads both the lone surrogate `ED A0 80` and
`EF BF BD` as `"\uFFFD"`.

## Concatenation

A string is decoded from a sequence of symbols by `concat d l = (l.map d).prod` in any target
monoid. `concat` is a monoid homomorphism from lists, so a total `d` gives a total sequence
decoder. Conversely, every homomorphic sequence decoder is a `concat` (`eq_concat_of_isHom`).
For partial `d`, `concatOpt d l` is `none` exactly when some symbol is rejected
(`concatOpt_eq_none_iff`).

**Totality is preserved; injectivity is not.**

| Condition on the codewords `d : α → FreeMonoid σ` or `α → String` | `concat d` injective? | Lean |
| --- | --- | --- |
| `d` injective | **necessary, not sufficient** | `injective_of_concat_injective`; counterexample `abCode = ["a", "b", "ab"]`, `abCode_concat` |
| nonempty and prefix-free | sufficient | `concat_injective_of_prefixFree`, `concat_injective_string_of_prefixFree` |
| injective and fixed length | sufficient (fixed length implies prefix-free) | `prefixFree_of_length` |
| injective single characters | sufficient | `concat_injective_of_char`, `prefixFree_singleton` |

`abBytes` repeats the counterexample over byte strings. The empty codeword alone already breaks
injectivity, because any sequence can be padded with it.

**Monoid cases and the others.** `concat` covers *context-free* encodings, in which each
symbol's spelling is independent of its neighbours and text is joined with `++`. Several
encodings here are not of that form, and the guide does not claim that they are:

| Case | Why it is not plain `concat` | Where it is handled |
| --- | --- | --- |
| UTF-8, UTF-16, Shift_JIS, UTF-EBCDIC byte decoders | variable-length codewords must be *segmented* first. The codes are prefix codes, so segmentation is deterministic | `UTF8.decodeOne`, `UTF16.decodeOne` (#9743); `CodewordDecoder.next` (#9764). `utf8Codeword` and `Decoders.utf16Codeword` decode exactly one codeword |
| UTF-16 and UTF-32 BOM schemes | an initial byte-order mark sets the byte order for the rest of the input (state). Several byte strings decode to the same text | `Decoders.utf16SchemeDec`, `utf32SchemeDec` (#9793): `FE FF 00 41`, `FF FE 41 00` and `00 41` all decode to `"A"` |
| WTF-8 | joining WTF-8 byte strings is not byte `++` when a high surrogate meets a low one | `WTF8.concat`, `toWTF16?_concat`, `concat_eq_append` (#9743) |
| WTF-16 to code points | `UTF16.encode` is not injective: `[D800, DC00]` and `[10000]` collide | inverse only on `PairFree` lists, `toCodePoints_encode_iff` (#9743) |
| `latin1+utf16` compact strings | the same text has a Latin-1 and a UTF-16 form; only one is `Canonical` | `CompactString.encode`, `eq_encode` (#9743) |
| graphemic alphabets (digraphs) | items such as Welsh `ng` overlap with single letters; greedy segmentation is a convention | `Graphemic.segment?`, `spell_of_segment?`, `cy_segment_ng` (#9762) |
| `nulAlias`, Crockford base32 values | several symbols decode to one value | `not_uniqueRep_nul`, `crockfordValue?_not_injOnDom` (#9762) |
| ISO-2022-JP and other shift-state encodings | modal state across the whole text | not covered |

The pipelines `charsToText` and `charsToUtf8` (`CharDecoder ⥤ ListHomDecoder _`) give the
monoid case for character decoders. `charsToUtf8` returns the UTF-8 bytes of the decoded text
(`concat_utf8Char_eq_utf8`). `partialCharsToText` is the partial version, natural for strict
renamings only.

## Coverage: ranges, density, NUL and uniqueness

Coverage is about the *value* side: which characters a character decoder can produce.
`codes d : Set ℕ` is the set of their code points. The density predicates are inclusions of
Mathlib intervals, so their endpoints are exact.

| Predicate | Meaning | Example (all proved) |
| --- | --- | --- |
| `CoversCodeRange d lo hi` | every scalar value in `[lo, hi]` is decoded (surrogates excluded) | `uint32Char` covers `0..10FFFF`; each core EBCDIC page covers `0..255` (`coversCodeRange_ebcdic_core`) |
| `DenseBelow S N` | `Set.Iio N ⊆ S` | `DenseBelow (codes natChar) 0xD800`, but not `0xD801` (`not_denseBelow_codes_natChar`) |
| `DenseOnIcc S lo hi` | `Set.Icc lo hi ⊆ S` | `denseOnIcc_codes_natChar : DenseOnIcc (codes natChar) 0xE000 0x10FFFF` |
| `DenseBelowExceptZero S N` | `Set.Ioo 0 N ⊆ S`, for codes that reserve 0 | |
| `HasRun S len` | some `Set.Ico lo (lo + len) ⊆ S` | `hasRun_of_denseBelow` |
| exact code set | | `codes asciiByte = Set.Iio 128`, `codes (some ∘ uint8Latin1) = Set.Iio 256`, `codes uint16Char = Set.Iio 0x10000 ∩ scalarValues` |
| `CoversText d s` | every character of `s` is decodable | `Latin.hexUpper` covers `"C0FFEE"` (#9762) |
| `CoversNul d`, `TextCoversNul d` | NUL can be produced | Latin-1, UTF-8 (`textCoversNul_utf8Dec`), `nulAlias`, every EBCDIC page (`coversNul_ebcdic`). Not `Hebrew.withFinals` (#9762) |
| `UniqueRep d c` | exactly one input decodes to `c` | `nulAlias` represents NUL twice (`not_uniqueRep_nul`) and everything else once |

UCS-2 is the standard pitfall: `uint16Char` misses every supplementary character
(`uint16Char_misses_astral`, for `U+1F600`). NUL matters for C strings and for formats that
reserve code 0. Modified UTF-8 (Java's `C0 80` for NUL) is outside the library: strict UTF-8
rejects `C0 80` as overlong.

## Feature and variant matrix

"Proved" means a Lean theorem checked by the kernel. "Checked" means a `#guard` evaluation; see
[What the evidence is](#what-the-evidence-is). A dash in the relation column means that no theorem
places that decoder in the extension order.

### Unicode encoding forms and schemes

| Encoding | Decoder | Total | Unique rep. | Lone surrogates | Relation to the foundation | PR |
| --- | --- | --- | --- | --- | --- | --- |
| ASCII | `asciiDec` | no | yes | — | `< utf8Dec`, `≤ latin1Dec` | #9723 |
| Latin-1 | `latin1Dec` | **yes** | yes | — | maximal | #9723 |
| UTF-8 (strict) | `utf8Dec` = `Decoders.utf8StrictDec` | no | yes | rejected | equal | #9723, #9793 |
| UTF-8 (one codeword) | `utf8Codeword` = `Decoders.utf8Codeword` | no | yes (`injOnDom_utf8Codeword`) | rejected | equal | #9723, #9793 |
| generalized UTF-8 | `UTF8.decode` to `CodePoint`s | no | yes | kept | — (not `String`-valued) | #9743 |
| UTF-16BE/LE, no BOM | `utf16Dec be` = `Decoders.utf16BytesDec e` | no | exact inverse (`decodeBytes_eq_some_iff`) | rejected | equal; `FF FE` reads as `U+FEFF` | #9723, #9793 |
| UTF-16 scheme (BOM) | `Decoders.utf16SchemeDec` | no | **no** | rejected | — | #9793 |
| UTF-32BE/LE | `Decoders.utf32BytesDec e`; unit: `uint32Char` = `UTF32.decodeUnit?` | no | exact inverse | rejected | unit decoder equal | #9793 |
| UTF-32 scheme (BOM) | `Decoders.utf32SchemeDec` | no | **no** | rejected | — | #9793 |
| WTF-8, exact scalars | `Decoders.wtf8StrictDec` | no | yes | rejected | `= utf8StrictDec` | #9793 |
| WTF-8, lossy scalars | `Decoders.wtf8LossyDec` | no | **no** | `U+FFFD` | `utf8Dec ≤ wtf8LossyDec` | #9793 |
| WTF-8 ↔ WTF-16 | `WTF8.ofWTF16`, `toWTF16?` | on all `List UInt16` | bijective | kept | — (code points) | #9743 |
| `latin1+utf16` | `CompactString.decode?` | no | one `Canonical` form per text | rejected (Canonical ABI traps) | — | #9743 |
| Punycode | `Unicode.Punycode` on `CodePoint` lists | no | `encode` injective | accepted | string transformation, not a character decoder | #9743 |

### Legacy charsets (#9764)

All are strict (no replacement mode). `Silmaril.Formats.Charsets.TextDecoder` turns a table into
a `ByteTextDecoder`, a `PCharDecoder`, a `FixedDecoder` and an element of `ByteTextOrder`
(`SingleByte.toByteTextDecoder`, `CodewordDecoder.toPCharDecoder`, …), and `byteTextDecoders`
lists all 42 by name.

| Charset | Variants | Total | Unique rep. | In the decoder order | Evidence |
| --- | --- | --- | --- | --- | --- |
| ISO/IEC 8859-*N* | parts 1–11, 13–16 (no part 12) | parts 1, 2, 4, 5, 9, 10, 13–16. Parts 3, 6, 7, 8 and 11 have 7, 45, 3, 36 and 8 unassigned bytes | every part (`injOnDom_iso8859`) | 8859-1 `= latin1Dec`; all `≥ asciiDec` | proved by `decide +kernel` over the generated tables; `00..9F` maps to `U+0000..U+009F` |
| windows-1252 | `microsoft` (5 bytes undefined), `whatwg` (total, C1 controls at those bytes) | WHATWG only | both | both `≥ asciiDec`; WHATWG maximal | proved |
| IBM EBCDIC | 037, 273, 277, 278, 280, 284, 285, 297, 500, 871, 1047, 1140–1149 | all 21 | all 21 (`injOnDom_ebcdic`) | all maximal; not `≥ asciiDec` (IBM037); core pages `≅` Latin-1 as character decoders | proved |
| UTF-EBCDIC (UTR #16) | one | no | not stated | renames into `natCharDec` | table facts proved; round trip over all 1,112,064 scalars *checked* |
| Shift_JIS | `jisX0208`, `windows31j`, `whatwg` profiles | no | not stated | `windows31j`, `whatwg` `≥ asciiDec`; `jisX0208` not | pointer corners and the ASCII relations proved; whole-table counts and digests *checked*; decode-only |

### Alphabets (#9762)

| Kind | Lean | Decoder | Notes |
| --- | --- | --- | --- |
| ordered alphabet of *n* characters | `Ordered` | `toCharDecoder : CharDecoder` on `Fin n`, `toInj`, `toPChar`, `valueDec` | inclusions and prefixes are renamings (`sub`, `prefixHom`) |
| graphemic alphabet | `Graphemic` | `toStrDecoder`, `toInj : InjDecoder String`; `textDec : ListHomDecoder String`; `segmentDec` on `String` | digraphs and marked letters; greedy `segment?` is a section of `textDec` (`textDec_segmentDec`) |
| radix digit tables | `Radix.*` | ordered | see the codec table below |
| exemplar sets | `Cldr.*` | ordered or graphemic | CLDR 49, main, auxiliary and index sets for `en fr de nl ga cy es ca eu pt it mt el sq da no is sv fi et lv lt pl cs sk sl hr hu ro bg sr uk ru tr` (34 European locales) and `ar he` |
| scripts | `Latin`, `Japanese`, `Arabic`, `Hebrew` | ordered | `Latin`: `upper lower cased binary octal decimal hexUpper hexLower alnumUpper alnumLower alnum`. `Japanese`: `hiraganaLetters hiraganaMarks katakanaLetters katakanaMarks gojuon gojuonHistorical iroha gojuonKatakana halfwidthKatakana halfwidthWide`. `Arabic`: `hijai abjadi basicLetters`, with abjad values. `Hebrew`: `letters withFinals finals`, with gematria values |
| phonetic | `Phonetic` | ordered or graphemic | IPA (2015 chart): `pulmonicSymbols vowelSymbols nonPulmonic otherSymbols ipaLetters ipaMarks diacritics suprasegmentals toneDiacritics toneLetters ties`. extIPA from the ICPLA 2025 chart, complete for its closed inventories: `extIpaLetters extIpaDiacritics extIpaConsonants extIpaExamples extIpaOtherSounds extIpaNotation extIpaSpeechLabels`, plus `extIpa2015Diacritics`. `voqs` from a **secondary** transcription |

Radix tables and the codecs that run on them. "Same table" means a theorem that the catalog table
equals, digit by digit, the table the existing codec already uses.

| Table | Codec namespace | Status |
| --- | --- | --- |
| `base32Rfc4648`, `base32Hex` | `Silmaril.Base32` (RFC 4648) | same table (`toRadix`) |
| `hexUpper`, `hexLower` | `Silmaril.Base16` | same table (`toRadix`) |
| `base64Std`, `base64Url` | `Silmaril.Base64` | same table (`toBase64`) |
| `base58Bitcoin` | `Silmaril.Base58.Internal.alphabet` | same table (`base58Bitcoin_internal`) |
| `base32Crockford`, `zBase32`, `bech32` | `Silmaril.Base32` | new codec objects `crockfordRadix`, `zBase32Radix`, `bech32Radix`. Bech32 checksums and Crockford check symbols are not implemented |
| `base64Imap`, `base64Bcrypt` | `Silmaril.Base64` | new codec objects `imapBase64`, `bcryptBase64` |
| `geohash`, `base45`, `base58Flickr`, `base58Ripple`, `base64Crypt`, `ascii85`, `base85Rfc1924`, `z85` | none | digit tables only. `z85` uses `=` as a digit, so it has no `toRadix` object |

## What the evidence is

The pages make four kinds of claims. Keep them apart when citing results.

1. **Kernel theorems about definitions.** Laws such as `no_common_extension_utf8_latin1`,
   `concat_injective_of_prefixFree`, `utf8Dec_eq_utf8StrictDec` and
   `Ordered.nonempty_hom_iff`. Under the repository policy they use only `propext`,
   `Classical.choice` and `Quot.sound`, and never `native_decide`.
2. **Kernel-checked facts about generated data.** `decide +kernel` over a table produced by a
   generator from a pinned source: the 8859, windows-1252 and EBCDIC facts, the CLDR exemplars
   and the alphabet laws. The kernel checks the Lean table. That the table matches its source is
   established by the generator's SHA-256 pins and regeneration check
   (`scripts/charsets/generate.py --check`, `scripts/alphabets/cldr.py check`), not by Lean.
3. **Executable checks (`#guard`).** Evaluated by the compiler at build time, not proved:
   the Shift_JIS whole-table digests and variant differences, and the UTF-EBCDIC round trip.
   These are observational checks against the generator's output.
4. **Transcriptions from charts and secondary sources.** extIPA is transcribed from the ICPLA
   2025 chart and matched against its Unicode text layer; a few 2015 encodings rest on UCD
   NamesList annotations. VoQS rests on a Wikipedia transcription, compared with the ICPLA chart
   only where that chart uses Unicode fonts; the primary VoQS article was not consulted. The Lean
   statements are exact about the tables; whether the tables match the standards rests on those
   sources.

Sources and hashes are listed on each family page and in [references.bib](../../../references.bib).

## Residual gaps

These limitations are part of the design. They are not missing work:

- **Lone surrogates, and strict vs lossy WTF-8.** `Char` and `String` cannot hold a lone
  surrogate, so every text-valued decoder chooses a projection. `wtf8StrictDec` rejects any
  surrogate and equals strict UTF-8 (`wtf8StrictDec_eq`). `wtf8LossyDec` replaces each surrogate
  with `U+FFFD`, so it extends UTF-8 but is not uniquely representing. Exact round trips need the
  code-point decoders `wtf8Dec` and `wtf16Dec`. Even there, `wtf16Dec` is total while `wtf8Dec`
  is not, so the renaming WTF-8 → WTF-16 is only lax (`isEmpty_wtf8Dec_hom_wtf16Dec`). Encoding
  code points as UTF-16 is injective only on `PairFree` lists.
- **No deterministic joins of conflicting decoders.** Two decoders have a common deterministic
  extension only if they agree wherever both succeed (`compatible_of_le`). Their least extension
  is then `orElse` (`orElse_isLUB`). UTF-8 and Latin-1, or Latin-1 and WHATWG windows-1252, have no
  common extension, and there is no greatest decoder at all (`not_exists_top`). The join of their
  graphs exists in `EncRel`, but it is not functional. Total decoders are maximal, so nothing
  strictly extends Latin-1, an EBCDIC page or WHATWG windows-1252. Meets (`meet_isGLB`) need
  decidable equality of values.
- **Validation is not proof.** `#guard` lines are evaluations of compiled code: the Shift_JIS
  table digests, the UTF-EBCDIC round trip and the charset bridge `Tests`. The generators' SHA-256
  pins and `--check` runs are Python. `decide +kernel` over a generated table proves facts about
  the Lean table, not about its source. Only kernel-checked theorems are claims about all inputs.

Across families:

- **Multi-byte legacy decoders are only partly placed.** UTF-EBCDIC and Shift_JIS have no
  `InjOnDom` theorem, and no theorem relates UTF-EBCDIC to `utf8Dec` or Shift_JIS profiles to each
  other in the extension order. Their codeword decoders rename into `natCharDec`, which says
  nothing about uniqueness.
- **Segmenting byte decoders are not factored through `concat`.** No theorem says that
  `utf8Dec` is "segment into codewords, then `concatOpt utf8Codeword`". The same holds for
  `CodewordDecoder.decode`.
- **No replacement mode.** Every decoder rejects ill-formed input. Neither Unicode §3.9
  maximal-subpart `U+FFFD` substitution nor the WHATWG `TextDecoder` replacement mode is
  modelled; `wtf8LossyDec` replaces only surrogates.
- **Lone surrogates are not `Char`s.** Text values are scalar strings. Surrogate-preserving
  data must stay in `CodePoint` lists (WTF-8/16).
- **Normalization.** Nothing is normalized. Precomposed and decomposed spellings are different
  strings for every coverage and lookup claim.

Foundation (#9723): `Decoder τ` is not yet proved equivalent to Mathlib's `Over τ`; `asciiDec` is
not yet proved to be the meet of `utf8Dec` and `latin1Dec`; closure of `HasSrc α` and
`IsWidthImage` under isomorphism is not claimed.

Unicode (#9743, #9793): no CESU-8, Modified UTF-8, UTF-7 or GB 18030; no IDNA (UTS #46); the
WTF-8 §6.1 encoder equation is stated in a comment, not proved; in the Canonical ABI bridge the
bytes written by the in-place inflate and deflate store loops are not proved equal to
`CompactString.payload`; the definitions are list-based specifications, not fast
implementations.

Alphabets (#9762): extIPA (2025) omits the chart's open-ended notation (timed pauses, free
labels, the content of bracketed spans), and lookup is by code points, so non-NFC input misses;
VoQS uses a secondary transcription with a recorded, unresolved inconsistency
(`voqs_pharyngeal_marks`); no Maghrebi abjad, no CLDR collation, no Katakana Phonetic
Extensions; greedy segmentation is proved sound (`textDec_segmentDec`) but not complete: a text
some item sequence spells may still be rejected.

Legacy (#9764): Shift_JIS is decode-only; the Shift_JIS tables and UTF-EBCDIC round trip are
executable checks, not kernel theorems; the `jisX0208` profile's C0/DEL bytes are a stated
profile choice; JIS X 0213, EUC-JP, ISO-2022-JP, non-Latin-1 EBCDIC pages and other windows-125x
pages are not included.

## Checking

The Lean snippets in this guide are compiled by CI in
[`Silmaril.Formats.TextDecoder.GuideExamples`](../../../Silmaril/Formats/TextDecoder/GuideExamples.lean);
keep the two in sync.

```sh
lake build --wfail Silmaril.Formats.TextDecoder.GuideExamples Silmaril.Formats.TextDecoder.Examples
lake build --wfail Silmaril.Formats.Unicode.Tests Silmaril.Formats.Alphabets.Examples
lake build --wfail Silmaril.Formats.Charsets.TextDecoder.Tests Silmaril.Formats.Charsets.ShiftJis.Tests
scripts/check-layout.sh
```
