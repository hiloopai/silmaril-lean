module

public import Silmaril.Formats.Parser.Relation.Defs
public import Silmaril.Encoding.Unicode
public import Silmaril.Formats.Utf16.Defs

@[expose] public section

/-!
# Text decoders as carrier parsers from bytes to strings

Each decoder here is a functional carrier parser `BytesParse String` built
from a repository decoder, so pulling a string format back along it
(`ParseAST.pull`) gives a byte format.  Different decoders give different byte
formats for the same string format.

* `utf8` is `Silmaril.Unicode.utf8?`, which is Lean's `String.fromUTF8?`.  It is
  strict: it accepts exactly the well-formed UTF-8 of Unicode §3.9 Table 3-7
  (RFC 3629).  Overlong forms, surrogate code points, values above `U+10FFFF`
  and truncated sequences are rejected (`Silmaril.Unicode.utf8?_sound`,
  `utf8?_complete`).  A leading `EF BB BF` is **not** stripped: it decodes to the
  character `U+FEFF`.
* `utf16 e` is `Silmaril.Unicode.utf16?` with the byte order fixed by
  `e : Silmaril.Formats.Utf16.Endian`.  These are the UTF-16BE and UTF-16LE
  encoding schemes (§3.10): odd lengths and unpaired or reversed surrogates are
  rejected, and an initial `FE FF` / `FF FE` is the character `U+FEFF` or
  `U+FFFE` of the text, not a byte-order mark.
* `utf16Bom` is the UTF-16 encoding scheme with a byte-order mark (§3.10,
  RFC 2781 §4.3).  An initial `FF FE` selects little-endian and an initial
  `FE FF` selects big-endian, and either mark is dropped.  Input without a mark
  is read as big-endian.  This is the same reading as
  `Silmaril.Formats.Utf16.schemeLanguage`, but that agreement is not proved
  here.

`utf8Pull R`, `utf16Pull e R` and `utf16BomPull R` are the byte formats
obtained from a string format `R`.  All three decoders are functional, so these
pulls preserve joins and nonempty meets, and `⊤` pulls back to the bytes that
decode (`Silmaril.Formats.Parser.Encoding.Thms`).
-/

namespace Silmaril.Formats.Parser.Encoding

universe v

/-- `true` for big-endian, the convention of `Silmaril.Unicode.utf16?`. -/
def isBig : Silmaril.Formats.Utf16.Endian → Bool
  | .big => true
  | .little => false

/-- Strict UTF-8 decoding as a carrier parser. -/
def utf8 : BytesParse String := ParseAST.ofPartial Silmaril.Unicode.utf8?

/-- Strict UTF-16BE or UTF-16LE decoding (no byte-order mark) as a carrier parser. -/
def utf16 (e : Silmaril.Formats.Utf16.Endian) : BytesParse String :=
  ParseAST.ofPartial (Silmaril.Unicode.utf16? (isBig e))

/-- The UTF-16 encoding scheme: an optional byte-order mark selects the byte order and is
dropped; without one the bytes are big-endian. -/
def utf16BomDecode (b : List UInt8) : Option String :=
  if b.take 2 = [0xFF, 0xFE] then Silmaril.Unicode.utf16? false (b.drop 2)
  else if b.take 2 = [0xFE, 0xFF] then Silmaril.Unicode.utf16? true (b.drop 2)
  else Silmaril.Unicode.utf16? true b

/-- UTF-16 with byte-order-mark detection as a carrier parser. -/
def utf16Bom : BytesParse String := ParseAST.ofPartial utf16BomDecode

instance (b : List UInt8) (s : String) : Decidable (utf8 b s) :=
  inferInstanceAs (Decidable (_ = some s))

instance (e : Silmaril.Formats.Utf16.Endian) (b : List UInt8) (s : String) :
    Decidable (utf16 e b s) :=
  inferInstanceAs (Decidable (_ = some s))

instance (b : List UInt8) (s : String) : Decidable (utf16Bom b s) :=
  inferInstanceAs (Decidable (_ = some s))

variable {A : Type v}

/-- The byte format of a string format under UTF-8. -/
def utf8Pull (R : StringParse A) : BytesParse A := ParseAST.pull utf8 R

/-- The byte format of a string format under UTF-16BE or UTF-16LE. -/
def utf16Pull (e : Silmaril.Formats.Utf16.Endian) (R : StringParse A) : BytesParse A :=
  ParseAST.pull (utf16 e) R

/-- The byte format of a string format under the UTF-16 scheme with a byte-order mark. -/
def utf16BomPull (R : StringParse A) : BytesParse A := ParseAST.pull utf16Bom R

/-- Transcoding as a carrier parser: decode UTF-16 in byte order `e`, encode UTF-8. -/
def utf16ToUtf8 (e : Silmaril.Formats.Utf16.Endian) : ParseAST (List UInt8) (List UInt8) :=
  ParseAST.comp (utf16 e) (ParseAST.graph Silmaril.Unicode.utf8)

end Silmaril.Formats.Parser.Encoding
