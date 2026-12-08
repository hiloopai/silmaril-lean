module

public import Silmaril.Formats.Compression.Zstd.Huffman.LiteralSection.Defs
import Silmaril.Formats.Compression.Zstd.Huffman.FourStream.Thms
import Silmaril.Formats.Compression.Zstd.Huffman.SingleStream.Thms
import Init.Omega

public section

/-! Completeness of the compressed literal-section header, envelope and
stream readers. -/

namespace Silmaril.Proofs.Formats.Compression.Zstd.Huffman.LiteralSection.Complete

open Silmaril.Formats.Compression.Zstd
open Silmaril.Formats.Compression.Zstd.Huffman
open Silmaril.Formats.Compression.Zstd.Huffman.LiteralSection

theorem decode_code (format : SizeFormat) : SizeFormat.decode format.code = format := by
  cases format <;> rfl

theorem readFields_complete {header : Header} {kind : Nat} {bytes rest : List UInt8}
    (wire : header.WireFor kind bytes) :
    ∃ first tail, bytes = first :: tail ∧
      Internal.readFields first (tail ++ rest) = .ok (header, rest) := by
  obtain ⟨first, tail, rfl, _, format, length, regenerated, compressed⟩ := wire
  refine ⟨first, tail, rfl, ?_⟩
  have formatEq : SizeFormat.decode (first.toNat / 4 % 4) = header.format := by
    rw [format, decode_code]
  have tailLength : tail.length = header.format.headerBytes - 1 := by
    simp only [List.length_cons] at length; omega
  have take : (tail ++ rest).take (header.format.headerBytes - 1) = tail := by
    rw [← tailLength]; simp
  have drop : (tail ++ rest).drop (header.format.headerBytes - 1) = rest := by
    rw [← tailLength]; simp
  obtain ⟨f, r, c⟩ := header
  simp only at formatEq regenerated compressed tailLength take drop
  simp only [Internal.readFields, formatEq, take, drop, tailLength, ne_eq, not_true_eq_false,
    ite_false, regenerated, compressed]

theorem cutEnvelope_complete {limits : Limits} {header : Header} {body rest : List UInt8}
    (length : body.length = header.compressed) (inputCap : header.extent ≤ limits.inputCap)
    (outputCap : header.regenerated ≤ limits.outputCap) :
    Internal.cutEnvelope limits header (body ++ rest) = .ok ⟨header, body, rest⟩ := by
  unfold Internal.cutEnvelope
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  rw [← length]
  simp

/-- The stream reader decodes a payload of the relation over a table laid
out by `TableWire`, under the caller's caps. -/
theorem readStreams_complete {limits : Limits} {header : Header} {declared : Nat}
    {input out : List UInt8} {tree : Weights.Tree} {table : SingleStream.Table}
    (layout : SingleStream.TableWire tree table)
    (wire : StreamsWire header table declared input out)
    (inputCap : declared ≤ limits.inputCap) (outputCap : header.regenerated ≤ limits.outputCap) :
    Internal.readStreams limits header declared input table = .ok out := by
  unfold StreamsWire at wire
  unfold Internal.readStreams
  split
  · rename_i one
    rw [ite_eq_left one] at wire
    obtain ⟨length, cursor, start, stream⟩ := wire
    simp only at length
    rw [← length, SingleStream.readStream_complete layout start stream]
    rfl
  · rename_i four
    rw [ite_eq_right four] at wire
    rw [FourStream.decodeTable_complete (limits := ⟨limits.inputCap, limits.outputCap⟩) layout wire
      inputCap outputCap]
    rfl

end Silmaril.Proofs.Formats.Compression.Zstd.Huffman.LiteralSection.Complete
