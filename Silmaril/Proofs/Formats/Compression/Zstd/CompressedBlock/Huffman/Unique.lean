module

public import Silmaril.Formats.Compression.Zstd.CompressedBlock.Huffman.Defs
import Silmaril.Formats.Compression.Zstd.CompressedBlock.Thms
import Silmaril.Formats.Compression.Zstd.Huffman.LiteralState.Thms

public section

/-! A compressed block with Huffman literals is determined by its limits,
prior state and body. -/

namespace Silmaril.Proofs.Formats.Compression.Zstd.CompressedBlock.Huffman.Unique

open Silmaril.Formats.Compression.Zstd
open Silmaril.Formats.Compression.Zstd.Huffman
open Silmaril.Formats.Compression.Zstd.CompressedBlock.Huffman

theorem blockWire_unique {profile : TreeDescription.Limits} {limits : CompressedBlock.Limits}
    {prior : State profile} {body : List UInt8} {result result' : Result profile}
    (wire : BlockWire limits prior body result) (wire' : BlockWire limits prior body result') :
    result = result' := by
  obtain ⟨parsed, _, literals, _, _, _, _, _, nextLiterals, sequences⟩ := wire
  obtain ⟨parsed', _, literals', _, _, _, _, _, nextLiterals', sequences'⟩ := wire'
  have := LiteralState.Wire.unique literals literals'
  subst this
  have block := CompressedBlock.Internal.SequenceWire.unique sequences sequences'
  simp only [CompressedBlock.Result.mk.injEq] at block
  obtain ⟨b, ⟨l, s⟩⟩ := result
  obtain ⟨b', ⟨l', s'⟩⟩ := result'
  simp only at block nextLiterals nextLiterals'
  obtain ⟨rfl, rfl⟩ := block
  rw [nextLiterals, nextLiterals']

end Silmaril.Proofs.Formats.Compression.Zstd.CompressedBlock.Huffman.Unique
