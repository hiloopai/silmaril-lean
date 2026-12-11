module

import Silmaril.Encoding.Base64
import Std.Data.HashMap

/-! # Ordinary `.tiktoken` rows

This pure reader accepts a strict profile of the output of tiktoken's
`dump_tiktoken_bpe`. See `docs/projects/formats/tokenization/tiktoken-format.md` for the
profile and the differences from upstream's Python loader.
-/

public section

namespace Silmaril.Formats.Tokenization.Tiktoken

/-- The decoded ordinary spelling and its original rank. In the upstream
encoding the rank also serves as the ordinary token ID. -/
structure Row where
  bytes : List UInt8
  rank : Nat
  deriving BEq, Repr

inductive ReadErrorKind where
  | invalidUtf8
  | invalidFields
  | invalidBase64
  | invalidRank
  | rankOutOfRange
  | duplicateSpelling (firstLine : Nat)
  | duplicateRank (firstLine : Nat)
  deriving BEq, Repr

/-- The first rejected row, with one-based physical line numbers. -/
structure ReadError where
  line : Nat
  kind : ReadErrorKind
  deriving BEq, Repr

private def readRank (text : String) : Except ReadErrorKind Nat := do
  if (text.startsWith "0" && text != "0") || !text.all Char.isDigit then
    throw .invalidRank
  if text.utf8ByteSize > 10 then throw .rankOutOfRange
  let some rank := text.toNat? | throw .invalidRank
  if rank > 0xffff_ffff then throw .rankOutOfRange
  return rank

private def readLine (wire : ByteArray) : Except ReadErrorKind Row := do
  let some text := String.fromUTF8? wire | throw .invalidUtf8
  let [token, rank] := text.splitOn " " | throw .invalidFields
  if token.isEmpty || rank.isEmpty then throw .invalidFields
  -- `Base64.decode?_eq_some_iff` characterizes exactly the canonical spelling.
  let some bytes := Silmaril.Base64.decode? .std true token | throw .invalidBase64
  return ⟨bytes, ← readRank rank⟩

private structure ReadState where
  rows : Array Row := #[]
  spellingLines : Std.HashMap (List UInt8) Nat := {}
  rankLines : Std.HashMap Nat Nat := {}

private def ReadState.addLine (state : ReadState) (line : Nat) (wire : ByteArray) :
    Except ReadError ReadState := do
  let row ← (readLine wire).mapError fun kind => ⟨line, kind⟩
  if let some first := state.spellingLines[row.bytes]? then
    throw ⟨line, .duplicateSpelling first⟩
  if let some first := state.rankLines[row.rank]? then
    throw ⟨line, .duplicateRank first⟩
  return ⟨state.rows.push row, state.spellingLines.insert row.bytes line,
    state.rankLines.insert row.rank line⟩

/-- Read an ordinary rank file in source order. Each line has canonical padded
standard Base64 for a nonempty spelling, one ASCII space, and a canonical
unsigned decimal rank in the `u32` range. LF ends a row. Empty input and an
unterminated last row are allowed. Spellings and ranks must each be unique.
Ranks can be sparse and out of order. -/
def read (input : ByteArray) : Except ReadError (Array Row) := do
  let mut state : ReadState := {}
  let mut line := 1
  let mut wire := ByteArray.empty
  for byte in input do
    if byte == 0x0a then
      state ← state.addLine line wire
      line := line + 1
      wire := ByteArray.empty
    else
      wire := wire.push byte
  if !wire.isEmpty then
    state ← state.addLine line wire
  return state.rows

end Silmaril.Formats.Tokenization.Tiktoken

end
