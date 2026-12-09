module

public import Silmaril.Languages.Starlark.Functions.Builtins.StringQuote.Unicode.Tables
public import Silmaril.Languages.Starlark.Lists.Core.Defs

@[expose] public section

namespace Silmaril.Languages.Starlark.Functions.Builtins

open Lists

def quoteNamedEscape : Nat → Option UInt8
  | 34 => some 34
  | 92 => some 92
  | 7 => some 97
  | 8 => some 98
  | 9 => some 116
  | 10 => some 110
  | 11 => some 118
  | 12 => some 102
  | 13 => some 114
  | _ => none

/-- Fixed-width lowercase hexadecimal, most significant digit first. -/
def quoteHex (tag : UInt8) (width code : Nat) : List UInt8 :=
  92 :: tag :: (List.range width).map fun digit =>
    let nibble := code / 16 ^ (width - 1 - digit) % 16
    UInt8.ofNat (if nibble < 10 then 48 + nibble else 87 + nibble)

/-- The string form of Go's syntax.Quote. Named escapes also cover the
two printable characters that must be escaped. -/
def quoteScalar (c : Char) : List UInt8 :=
  let code := c.toNat
  match quoteNamedEscape code with
  | some escaped => [92, escaped]
  | none =>
    if unicodePrintRanges.contains code then String.utf8EncodeChar c
    else if code < 32 ∨ code = 127 then quoteHex 120 2 code
    else if code < 65536 then quoteHex 117 4 code
    else quoteHex 85 8 code

/-- On a failed UTF-8 decode, consume just the offending byte. A valid
encoding of U+FFFD takes the scalar branch. -/
def quoteFold {α : Type} (source : ByteArray) (emit : α → List UInt8 → α) (offset : Nat) (acc : α) : α :=
  if h : offset < source.size then
    match source.utf8DecodeChar? offset with
    | some c =>
      have := c.utf8Size_pos
      quoteFold source emit (offset + c.utf8Size) (emit acc (quoteScalar c))
    | none =>
      quoteFold source emit (offset + 1) (emit acc (quoteHex 120 2 source[offset].toNat))
  else acc
termination_by source.size - offset

/-- Measure the exact quoted length using only one scalar or byte escape
at a time. Both delimiting double quotes count toward the limit. -/
def quoteStringSize (source : ByteArray) : Nat :=
  quoteFold source (fun size piece => size + piece.length) 0 2

/-- Assemble a quote whose size the caller has already checked. -/
def quoteStringBytes (source : ByteArray) : List UInt8 :=
  34 :: (quoteFold source (fun bytes piece => piece.reverse ++ bytes) 0 []).reverse ++ [34]

/-- Standalone checked rendering. Composite formats measure the sum of
their pieces before calling the same assembler. -/
def quoteString (source : ByteArray) : Except Error (Array UInt8) := do
  checkSequenceSize (quoteStringSize source)
  return (quoteStringBytes source).toArray

end Silmaril.Languages.Starlark.Functions.Builtins
