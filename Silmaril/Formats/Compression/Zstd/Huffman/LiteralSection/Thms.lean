module

public import Silmaril.Formats.Compression.Zstd.Huffman.LiteralSection.Defs
import Silmaril.Proofs.Formats.Compression.Zstd.Huffman.LiteralSection.Complete
import Silmaril.Proofs.Formats.Compression.Zstd.Huffman.LiteralSection.Contracts

public section

namespace Silmaril.Formats.Compression.Zstd.Huffman.LiteralSection

/-- A successful header consumes exactly the bytes specified by its size
    format and identifies both little-endian sizes. -/
theorem readHeader_sound {input body : List UInt8} {header : Header}
    (success : readHeader input = .ok (header, body)) :
    ∃ bytes, input = bytes ++ body ∧ header.Wire bytes :=
  Proofs.Formats.Compression.Zstd.Huffman.LiteralSection.readHeader_sound success

namespace Internal

theorem readFields_sound {first : UInt8} {rest body : List UInt8} {header : Header}
    (success : readFields first rest = .ok (header, body)) :
    ∃ bytes, first :: rest = bytes ++ body ∧ header.WireFor (first.toNat % 4) bytes :=
  Proofs.Formats.Compression.Zstd.Huffman.LiteralSection.readFields_sound success

theorem cutEnvelope_sound {limits : Limits} {header : Header} {body : List UInt8} {envelope : Envelope}
    (success : cutEnvelope limits header body = .ok envelope) :
    envelope.header = header ∧ body = envelope.body ++ envelope.rest ∧
      envelope.body.length = header.compressed ∧ header.extent ≤ limits.inputCap ∧
      header.regenerated ≤ limits.outputCap :=
  Proofs.Formats.Compression.Zstd.Huffman.LiteralSection.cutEnvelope_sound success

theorem readStreams_sound {limits : Limits} {header : Header} {declared : Nat} {input : List UInt8}
    {table : SingleStream.Table} {literals : List UInt8}
    (success : readStreams limits header declared input table = .ok literals) :
    StreamsWire header table declared input literals ∧ literals.length = header.regenerated :=
  Proofs.Formats.Compression.Zstd.Huffman.LiteralSection.readStreams_sound success

end Internal

/-- Success witnesses the exact header, tree and stream partition. The
    regenerated size is exact and both caller caps hold. -/
theorem read_sound {limits : Limits} {input : List UInt8} {result : Prefix}
    (success : read limits input = .ok result) :
    Wire limits input result ∧ result.consumed ≤ limits.inputCap ∧
      result.literals.length = result.header.regenerated ∧ result.header.regenerated ≤ limits.outputCap :=
  Proofs.Formats.Compression.Zstd.Huffman.LiteralSection.read_sound success

theorem suffix_exact {limits : Limits} {input : List UInt8} {result : Prefix}
    (wire : Wire limits input result) : input.drop result.consumed = result.rest :=
  Proofs.Formats.Compression.Zstd.Huffman.LiteralSection.suffix_exact wire

/-- The one- or four-stream reader decodes a payload of the relation over a
table laid out by `TableWire`, under the caller's caps. -/
theorem readStreams_complete {limits : Limits} {header : Header} {declared : Nat}
    {input out : List UInt8} {tree : Weights.Tree} {table : SingleStream.Table}
    (layout : SingleStream.TableWire tree table)
    (wire : StreamsWire header table declared input out)
    (inputCap : declared ≤ limits.inputCap) (outputCap : header.regenerated ≤ limits.outputCap) :
    Internal.readStreams limits header declared input table = .ok out :=
  Proofs.Formats.Compression.Zstd.Huffman.LiteralSection.Complete.readStreams_complete layout wire
    inputCap outputCap

end Silmaril.Formats.Compression.Zstd.Huffman.LiteralSection
