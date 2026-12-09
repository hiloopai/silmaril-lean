module

public import Silmaril.Formats.TextDecoder.Coverage.Defs
public import Silmaril.Encoding.Unicode
public import Silmaril.Encoding.Ascii

/-!
# Byte-to-text decoders

A fixed byte-input partial text decoder is a function
`ByteTextDecoder = List UInt8 → Option String`.  The proof carrier is
`List UInt8`, as in `Silmaril.Encoding`; the adapters `onBytes` and
`onByteArray` run a decoder on `Silmaril.Formats.Bytes` and `ByteArray`, and
`ofByteArrayFn` turns an executable `ByteArray` decoder into a
`ByteTextDecoder`.

## The specific lattice of text encodings `Bytes → String`

* **Fixed decoders** are ordered by graph extension, `ByteTextOrder =
  PDec (List UInt8) String`; `d ≤ e` means `e` decodes every input `d` decodes,
  identically.
* **Below each fixed decoder** the restrictions form a complete lattice,
  `Set.Iic d` (instance from `Partial.Thms`), isomorphic to the subsets of the
  inputs `d` accepts.
* **Globally**, `ByteTextRel = EncRel (List UInt8) String` (relations between
  byte strings and texts) is a complete lattice, and `graphEmb` embeds the
  decoders into it as exactly the functional (deterministic) relations.
* **The global deterministic join fails**: UTF-8 and Latin-1 decode
  `[0xC3, 0xA9]` to `"é"` and `"Ã©"`, so they have no common extension, and the
  relational join of their graphs is not functional.  Total decoders (Latin-1)
  are maximal.

Concrete decoders: `asciiDec` (`Ascii.decode?`), `utf8Dec` (`Unicode.utf8?`,
Lean's `String.fromUTF8?`), `utf16Dec` (`Unicode.utf16?`) and `latin1Dec`
(`Unicode.latin1`, total).  `asciiDec` lies below both `utf8Dec` and
`latin1Dec`.
-/

@[expose] public section

namespace Silmaril.Formats.TextDecoder

/-- A partial decoder from byte strings to text. -/
abbrev ByteTextDecoder := List UInt8 → Option String

/-- Byte-to-text decoders in the graph-extension order. -/
abbrev ByteTextOrder := PDec (List UInt8) String

/-- Relations between byte strings and texts: a complete lattice. -/
abbrev ByteTextRel := EncRel (List UInt8) String

/-- ASCII: bytes `< 0x80`, one character each. -/
def asciiDec : ByteTextDecoder := Ascii.decode?

/-- UTF-8 (RFC 3629), through Lean's `String.fromUTF8?`. -/
def utf8Dec : ByteTextDecoder := Unicode.utf8?

/-- UTF-16, little- or big-endian; unpaired surrogates are rejected. -/
def utf16Dec (bigEndian : Bool) : ByteTextDecoder := Unicode.utf16? bigEndian

/-- ISO-8859-1: total, one character per byte. -/
def latin1Dec : ByteTextDecoder := fun b => some (Unicode.latin1 b)

/-! ## Adapters -/

/-- Run a decoder on `Silmaril.Formats.Bytes`. -/
def onBytes (d : ByteTextDecoder) (b : Formats.Bytes) : Option String := d b.toList

/-- Run a decoder on a `ByteArray`. -/
def onByteArray (d : ByteTextDecoder) (b : ByteArray) : Option String := d b.data.toList

/-- An executable `ByteArray` decoder as a `ByteTextDecoder`. -/
def ofByteArrayFn (d : ByteArray → Option String) : ByteTextDecoder := fun l => d l.toByteArray

end Silmaril.Formats.TextDecoder
