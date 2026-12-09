module

public import Silmaril.Languages.Starlark.Functions.Builtins.StringQuote.Defs

public section

namespace Silmaril.Languages.Starlark.Functions.Builtins

open Lists

/-- Classification by membership in the pinned printability table.
The hexadecimal escape rules share the fixed-width byte spelling. -/
inductive QuotesScalar (c : Char) : List UInt8 → Prop where
  | named {escape : UInt8} : quoteNamedEscape c.toNat = some escape → QuotesScalar c [92, escape]
  | printable : quoteNamedEscape c.toNat = none → unicodePrintRanges.Covers c.toNat →
      QuotesScalar c (String.utf8EncodeChar c)
  | control : quoteNamedEscape c.toNat = none → ¬ unicodePrintRanges.Covers c.toNat →
      (c.toNat < 32 ∨ c.toNat = 127) → QuotesScalar c (quoteHex 120 2 c.toNat)
  | bmp : quoteNamedEscape c.toNat = none → ¬ unicodePrintRanges.Covers c.toNat →
      32 ≤ c.toNat → c.toNat ≠ 127 → c.toNat < 65536 → QuotesScalar c (quoteHex 117 4 c.toNat)
  | supplementary : quoteNamedEscape c.toNat = none → ¬ unicodePrintRanges.Covers c.toNat →
      65536 ≤ c.toNat → QuotesScalar c (quoteHex 85 8 c.toNat)

/-- A valid next unit has an encoded scalar as its prefix. Otherwise the
next byte alone becomes an escape and the following byte is reconsidered. -/
inductive QuoteBodies (source : ByteArray) : Nat → List UInt8 → Prop where
  | done {offset : Nat} : source.size ≤ offset → QuoteBodies source offset []
  | scalar {offset : Nat} {c : Char} {piece rest : List UInt8} {tail : ByteArray} :
      source.extract offset source.size = (String.utf8EncodeChar c).toByteArray ++ tail →
      QuotesScalar c piece → QuoteBodies source (offset + c.utf8Size) rest →
      QuoteBodies source offset (piece ++ rest)
  | malformed {offset : Nat} {rest : List UInt8} (reached : offset < source.size) :
      (∀ c tail, source.extract offset source.size ≠ (String.utf8EncodeChar c).toByteArray ++ tail) →
      QuoteBodies source (offset + 1) rest →
      QuoteBodies source offset (quoteHex 120 2 source[offset].toNat ++ rest)

@[expose] def QuotedStringBytes (source : ByteArray) (bytes : List UInt8) : Prop :=
  ∃ body, QuoteBodies source 0 body ∧ bytes = 34 :: body ++ [34]

inductive QuotesString (source : ByteArray) : Except Error (Array UInt8) → Prop where
  | rendered {bytes : List UInt8} : QuotedStringBytes source bytes → bytes.length ≤ sequenceSizeLimit →
      QuotesString source (.ok bytes.toArray)
  | oversized {bytes : List UInt8} : QuotedStringBytes source bytes → sequenceSizeLimit < bytes.length →
      QuotesString source (.error (.sequenceSizeLimit bytes.length))

end Silmaril.Languages.Starlark.Functions.Builtins
