module

public import Silmaril.Formats.TextDecoder.Bytes.Defs
public import Silmaril.Formats.TextDecoder.Instances.Defs
public import Silmaril.Formats.Unicode.UTF8.Defs
public import Silmaril.Formats.Unicode.UTF16.Defs
public import Silmaril.Formats.Unicode.UTF32.Defs
public import Silmaril.Formats.Unicode.WTF8.Defs

/-!
# `Formats.Unicode` as `Formats.TextDecoder` objects

Integration adapters between the encodings of `Silmaril.Formats.Unicode` and the decoder
interface of `Silmaril.Formats.TextDecoder` (`docs/formats/text-decoders.md`).

* Byte-to-text decoders (`ByteTextDecoder = List UInt8 → Option String`): strict UTF-8
  (`utf8StrictDec`), UTF-16BE/LE and the UTF-16 BOM scheme (`utf16BytesDec`, `utf16SchemeDec`),
  UTF-32BE/LE and the UTF-32 BOM scheme (`utf32BytesDec`, `utf32SchemeDec`), and the two
  scalar projections of WTF-8 (`wtf8StrictDec`, `wtf8LossyDec`).
* Character decoders (`PCharDecoder`): one strict UTF-8 codeword (`utf8CodewordDec`), one
  strict UTF-16 codeword (`utf16CodewordDec`), one UTF-32 code unit (`utf32UnitDec`).

`Silmaril.Formats.Unicode.TextDecoder.Thms` proves that the foundation's `utf8Dec`,
`utf16Dec`, `utf8Codeword`, `natChar` and `uint32Char` are these, and places WTF-8 in the
extension order. Punycode is a whole-string transformation and stays a string decoder
(`Silmaril.Formats.Unicode.Punycode`, reusing `Silmaril.Encoding.Punycode`).
-/

@[expose] public section

namespace Silmaril.Formats.Unicode.Decoders

open Silmaril.Formats.TextDecoder
open Silmaril.Formats.Utf16 (Endian)

/-- Strict UTF-8 (whole string). -/
def utf8StrictDec : ByteTextDecoder := fun b => (UTF8.decodeStrict b).map String.ofList

/-- Strict UTF-16BE or UTF-16LE; an initial `FE FF`/`FF FE` is text. -/
def utf16BytesDec (e : Endian) : ByteTextDecoder := fun b => (UTF16.decodeBytes e b).map String.ofList

/-- The UTF-16 encoding scheme: an initial byte-order mark is removed and selects the order. -/
def utf16SchemeDec : ByteTextDecoder := fun b => (UTF16.decodeScheme b).map String.ofList

/-- Strict UTF-32BE or UTF-32LE. -/
def utf32BytesDec (e : Endian) : ByteTextDecoder := fun b => (UTF32.decodeBytes e b).map String.ofList

/-- The UTF-32 encoding scheme. -/
def utf32SchemeDec : ByteTextDecoder := fun b => (UTF32.decodeScheme b).map String.ofList

/-- WTF-8, exact scalar projection: `none` on any surrogate (equal to strict UTF-8). -/
def wtf8StrictDec : ByteTextDecoder := fun b => (WTF8.toScalars? b).map String.ofList

/-- WTF-8, lossy scalar projection: each surrogate becomes `U+FFFD`. -/
def wtf8LossyDec : ByteTextDecoder := fun b => (WTF8.toScalarsLossy b).map String.ofList

/-- Exactly one strict UTF-8 codeword. -/
def utf8Codeword (b : List UInt8) : Option Char :=
  match UTF8.decodeOneStrict b with
  | some (c, []) => some c
  | _ => none

/-- Exactly one strict UTF-16 codeword (one unit, or a surrogate pair). -/
def utf16Codeword (us : List UInt16) : Option Char :=
  match UTF16.decodeOne us with
  | some (c, []) => some c
  | _ => none

/-- One strict UTF-8 codeword, as a partial character decoder. -/
def utf8CodewordDec : PCharDecoder := ⟨List UInt8, utf8Codeword⟩

/-- One strict UTF-16 codeword, as a partial character decoder. -/
def utf16CodewordDec : PCharDecoder := ⟨List UInt16, utf16Codeword⟩

/-- One UTF-32 code unit, as a partial character decoder. -/
def utf32UnitDec : PCharDecoder := ⟨UInt32, UTF32.decodeUnit?⟩

end Silmaril.Formats.Unicode.Decoders

end
