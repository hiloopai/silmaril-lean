module

public import Silmaril.Formats.TextDecoder.Bytes.Defs
public import Silmaril.Formats.TextDecoder.Instances.Defs
public import Silmaril.Formats.Unicode.UTF8.Defs
public import Silmaril.Formats.Unicode.UTF16.Defs
public import Silmaril.Formats.Unicode.UTF32.Defs
public import Silmaril.Formats.Unicode.WTF8.Defs
public import Silmaril.Formats.Unicode.Punycode.Defs

/-!
# `Formats.Unicode` as `Formats.TextDecoder` objects

Bridges between the encodings of `Silmaril.Formats.Unicode` and the decoder interface of
`Silmaril.Formats.TextDecoder` (`docs/formats/text-decoders.md`).

## Exactly one codeword

`exactlyOne step` turns a stream step (`List σ → Option (α × List σ)`: one codeword and the
rest) into a decoder of *exactly one* codeword. `single?` does the same for a whole-list
decoder. Every codeword decoder below is one of these:

| decoder | source | value | |
|---|---|---|---|
| `utf8Codeword` | `List UInt8` | `Char` | strict, `exactlyOne UTF8.decodeOneStrict` |
| `utf8CPCodeword` | `List UInt8` | `CodePoint` | generalized (surrogates kept), `exactlyOne UTF8.decodeOne` |
| `utf16Codeword` | `List UInt16` | `Char` | strict, `exactlyOne UTF16.decodeOne` |
| `utf16CPCodeword` | `List UInt16` | `CodePoint` | WTF-16, `single? ∘ UTF16.toCodePoints` |
| `utf16ByteCodeword e` | `List UInt8` | `Char` | UTF-16BE/LE bytes of one codeword |
| `utf32ByteCodeword e` | `List UInt8` | `Char` | UTF-32BE/LE bytes of one code unit |

Codeword decoders never interpret a byte-order mark: `FE FF` read as UTF-16BE is
`U+FEFF`. Byte-order marks belong to the whole-text *encoding schemes* (`utf16SchemeDec`,
`utf32SchemeDec`).

## Renamings through `natChar` and the rejection sentinel

A strict renaming `X ⟶ natCharDec` must send *rejected* inputs to rejected numbers. A
codeword decoder renames to `ℕ` by taking the code point of the generalized codeword. That
number already decodes correctly for surrogates, because `natChar` rejects them. A
non-codeword is sent to `rejectedCode = 0x110000`, the first number outside the codespace,
which `natChar` rejects (`codeOrReject`). In the other direction, `utf8OfNat`/`utf16OfNat`
encode a number below `0x110000` with Table 3-6 or the surrogate-pair formula. A surrogate
number then gives an encoded surrogate, which the strict decoders reject. A number outside
the codespace gives a fixed rejected sentinel codeword (`[0xFF]`, resp. `[]`). The renamings
themselves (`utf8CodewordToNat`, `natToUtf8Codeword`, …) are in `Thms`.

## Canonical domains

`Dom X` is the canonical valid domain of a partial character decoder: the inputs it accepts.
`domDec X` is the *total* decoder on it. A strict renaming restricts to the domains
(`domMap` in `Thms`, functorial as `domFunctor`). `domIncl X` includes the domain back into
`X`. The domains of the codeword decoders are the valid-domain types:

- `Dom utf8CodewordDec`: the strict UTF-8 codewords;
- `Dom utf16CodewordDec`: the strict UTF-16 codewords;
- `Dom uint32CharDec`: the valid UTF-32 units;
- `Dom natCharDec`: the scalar values as numbers.

`Thms` proves that these are isomorphic as injective decoders. The isomorphisms are the
restrictions of the sentinel renamings, so no sentinel is ever reached on a valid domain.

## Whole-text decoders

* `ByteTextDecoder`s (scalar values, `String`):
  * strict UTF-8 (`utf8StrictDec`);
  * UTF-16BE/LE and UTF-32BE/LE (`utf16BytesDec e`, `utf32BytesDec e`, where an initial mark
    is text);
  * the BOM schemes (`utf16SchemeDec`, `utf32SchemeDec`, where a mark is removed and selects
    the byte order, and the default is big-endian);
  * the two scalar projections of WTF-8 (`wtf8StrictDec`, `wtf8LossyDec`).
* Code-point targets, which are *not* `Char`:
  * `wtf8Dec`: `List UInt8 → Option (List CodePoint)`;
  * `wtf16Dec`: `List UInt16 → Option (List CodePoint)`, total;
  * `punycodeDec`: `List Char → Option (List CodePoint)`.
* `punycodeTextDec`: Punycode to `Option String`, rejecting surrogate results. It is a
  whole-string decoder. It is not `concatOpt` of a character decoder, and decoding does not
  respect `++` (see the tests).
-/

@[expose] public section

namespace Silmaril.Formats.Unicode.Decoders

open Silmaril.Formats.TextDecoder
open Silmaril.Formats.Utf16 (Endian)

/-! ## Reusable helpers -/

/-- Exactly one codeword: run one step and require that nothing is left. -/
def exactlyOne {σ α : Type} (step : List σ → Option (α × List σ)) (b : List σ) :
    Option α :=
  match step b with
  | some (a, []) => some a
  | _ => none

/-- The only element of a one-element list. -/
def single? {α : Type} : List α → Option α
  | [a] => some a
  | _ => none

/-- The rejection sentinel of the renamings into `natChar`: the first number outside the
codespace. -/
def rejectedCode : Nat := 0x110000

/-- A code point as a number; `none` becomes `rejectedCode`. -/
def codeOrReject : Option CodePoint → Nat
  | some cp => cp.val
  | none => rejectedCode

/-! ## Codeword decoders -/

/-- Exactly one strict UTF-8 codeword. -/
def utf8Codeword : List UInt8 → Option Char := exactlyOne UTF8.decodeOneStrict

/-- Exactly one generalized UTF-8 codeword (surrogate code points allowed). -/
def utf8CPCodeword : List UInt8 → Option CodePoint := exactlyOne UTF8.decodeOne

/-- Exactly one strict UTF-16 codeword (one unit, or a surrogate pair). -/
def utf16Codeword : List UInt16 → Option Char := exactlyOne UTF16.decodeOne

/-- Exactly one WTF-16 code point: one unit (a lone surrogate allowed), or a pair. -/
def utf16CPCodeword (us : List UInt16) : Option CodePoint := single? (UTF16.toCodePoints us)

/-- Exactly one strict UTF-16 codeword, serialized in byte order `e`. -/
def utf16ByteCodeword (e : Endian) (b : List UInt8) : Option Char :=
  (Silmaril.Formats.Utf16.units e b).bind utf16Codeword

/-- Exactly one UTF-32 code unit, serialized in byte order `e`. -/
def utf32ByteCodeword (e : Endian) (b : List UInt8) : Option Char :=
  (UTF32.units e b).bind fun us => (single? us).bind UTF32.decodeUnit?

/-- UTF-8 of a number: Table 3-6 below `0x110000`, the rejected `[0xFF]` otherwise. -/
def utf8OfNat (n : Nat) : List UInt8 := if n < 0x110000 then UTF8.encodeNat n else [0xFF]

/-- UTF-16 of a number: one unit or a surrogate pair below `0x110000`, `[]` otherwise. -/
def utf16OfNat (n : Nat) : List UInt16 := if n < 0x110000 then UTF16.encodeNat n else []

/-- A UTF-32 code unit of a number: the number below `0x110000`, `0x110000` otherwise. -/
def utf32OfNat (n : Nat) : UInt32 := if n < 0x110000 then UInt32.ofNat n else 0x110000

/-! ### As partial character decoders -/

/-- One strict UTF-8 codeword. -/
def utf8CodewordDec : PCharDecoder := ⟨List UInt8, utf8Codeword⟩

/-- One strict UTF-16 codeword, as code units. -/
def utf16CodewordDec : PCharDecoder := ⟨List UInt16, utf16Codeword⟩

/-- One strict UTF-16BE (`.big`) or UTF-16LE (`.little`) codeword, as bytes. -/
def utf16ByteCodewordDec (e : Endian) : PCharDecoder := ⟨List UInt8, utf16ByteCodeword e⟩

/-- One UTF-32 code unit. -/
def utf32UnitDec : PCharDecoder := ⟨UInt32, UTF32.decodeUnit?⟩

/-- One UTF-32BE or UTF-32LE code unit, as bytes. -/
def utf32ByteCodewordDec (e : Endian) : PCharDecoder := ⟨List UInt8, utf32ByteCodeword e⟩

/-- One generalized UTF-8 codeword, decoded to a code point. -/
def utf8CPCodewordDec : Decoder (Option CodePoint) := ⟨List UInt8, utf8CPCodeword⟩

/-- One WTF-16 code point, decoded from code units. -/
def utf16CPCodewordDec : Decoder (Option CodePoint) := ⟨List UInt16, utf16CPCodeword⟩

/-! ## Canonical domains -/

open CategoryTheory

/-- The inputs a partial character decoder accepts. -/
def Dom (X : PCharDecoder) : Type := {a : X.Src // (X.dec a).isSome}

/-- The total decoder on the canonical domain. -/
def domDec (X : PCharDecoder) : CharDecoder := ⟨Dom X, fun a => (X.dec a.1).get a.2⟩

/-- The canonical domain is a strictly renamed part of the decoder. -/
def domIncl (X : PCharDecoder) : totalToPartial.obj (domDec X) ⟶ X :=
  ⟨Subtype.val, fun a => (Option.some_get a.2).symm⟩

/-! ## Whole-text byte decoders -/

/-- Strict UTF-8 (whole string). -/
def utf8StrictDec : ByteTextDecoder := fun b => (UTF8.decodeStrict b).map String.ofList

/-- Strict UTF-16BE or UTF-16LE; an initial `FE FF`/`FF FE` is text. -/
def utf16BytesDec (e : Endian) : ByteTextDecoder :=
    fun b => (UTF16.decodeBytes e b).map String.ofList

/-- The UTF-16 encoding scheme: an initial byte-order mark is removed and selects the order. -/
def utf16SchemeDec : ByteTextDecoder := fun b => (UTF16.decodeScheme b).map String.ofList

/-- Strict UTF-32BE or UTF-32LE. -/
def utf32BytesDec (e : Endian) : ByteTextDecoder :=
    fun b => (UTF32.decodeBytes e b).map String.ofList

/-- The UTF-32 encoding scheme. -/
def utf32SchemeDec : ByteTextDecoder := fun b => (UTF32.decodeScheme b).map String.ofList

/-- WTF-8, exact scalar projection: `none` on any surrogate (equal to strict UTF-8). -/
def wtf8StrictDec : ByteTextDecoder := fun b => (WTF8.toScalars? b).map String.ofList

/-- WTF-8, lossy scalar projection: each surrogate becomes `U+FFFD`. -/
def wtf8LossyDec : ByteTextDecoder := fun b => (WTF8.toScalarsLossy b).map String.ofList

/-! ## Whole-text decoders with code-point targets -/

/-- WTF-8 bytes to their (pair-free) code points; `none` unless well-formed. -/
def wtf8Dec : Decoder (Option (List CodePoint)) := ⟨List UInt8, WTF8.decode?⟩

/-- WTF-16 code units to code points: total (pairs combine, lone surrogates stay). -/
def wtf16Dec : Decoder (Option (List CodePoint)) :=
    ⟨List UInt16, fun us => some (UTF16.toCodePoints us)⟩

/-- Punycode (RFC 3492) to code points; `none` on malformed input. -/
def punycodeDec : Decoder (Option (List CodePoint)) := ⟨List Char, Punycode.decode?⟩

/-- Punycode to text; `none` also when the result contains a surrogate code point. -/
def punycodeTextDec : Decoder (Option String) :=
  ⟨List Char, fun s => (Punycode.decodeChars? s).map String.ofList⟩

end Silmaril.Formats.Unicode.Decoders

end
