module

public import Silmaril.Formats.Compression.Lz4Raw.Defs

/-! Bounded LZ4 linked-block history, independent of frame parsing. -/

@[expose] public section

namespace Silmaril.Formats.Compression.Lz4Raw.History

def limit : Nat := 64 * 1024

/-- Retain the standard LZ4 linked-block history suffix. -/
def recent (bytes : List UInt8) : List UInt8 :=
  bytes.drop (bytes.length - limit)

/-- Evolve history after one decoded block. -/
def advance (history block : List UInt8) : List UInt8 :=
  recent (history ++ block)

inductive Error where
  | offset
  | tail
  | parse (cause : Lz4Raw.Error)
  deriving DecidableEq, Repr

/-- Expand a parsed raw block against a bounded prior history. Matches read
from the joined history/current output, so overlap copies see their own bytes. -/
def expand (history : List UInt8) (block : Block) : Except Error (List UInt8) :=
  go history [] block
where
  go (history out : List UInt8) : Block → Except Error (List UInt8)
    | .final literals =>
      if TailValid none literals.length then .ok (out ++ literals) else .error .tail
    | .more sequence rest =>
      let withLiterals := out ++ sequence.literals
      let source := history ++ withLiterals
      if 0 < sequence.offset ∧ sequence.offset ≤ source.length then
        let copied := Deflate.copyBack sequence.offset source sequence.length
        let suffix := copied.drop source.length
        go history (withLiterals ++ suffix) rest
      else .error .offset

/-- Parse and expand one exact raw block with the supplied history and
bounded expected output. The frame layer supplies block boundaries. -/
def decode (history : List UInt8) (bounds : Bounds) (input : List UInt8) :
    Except Error (List UInt8) := do
  let block ← Lz4Raw.parse bounds input |>.mapError .parse
  expand (recent history) block

/-- Decode a complete raw block when only an output cap is known. The frame
layer supplies the exact compressed slice, while the block grammar determines
the decoded length. -/
def decodeBounded (history : List UInt8) (compressedSize outputCap : Nat)
    (input : List UInt8) : Except Error (List UInt8) := do
  let bounds : Lz4Raw.Bounds :=
    ⟨compressedSize, compressedSize, outputCap, outputCap⟩
  let block ← Lz4Raw.Internal.parseWith false bounds input |>.mapError .parse
  expand (recent history) block

end Silmaril.Formats.Compression.Lz4Raw.History
