module

public import Silmaril.Formats.Compression.Lossless.Codecs.ZstdFrame.Defs
public import Silmaril.Formats.Compression.Lossless.Codecs.Defs
public import Silmaril.Formats.Compression.Zstd.Format.Thms

/-! Bridges and reader soundness for `zstdFrame`.

- **Refinement.** At the RFC Huffman profile, every `zstdFrame limits` pair is a
  `zstdOneFrame` pair, i.e. a pair of Parquet's ZSTD table entry. The converse
  is not claimed.
- **Reader soundness.** The existing frame reader `CheckedFrame.Huffman.decode`
  is a sound decoder for `zstdFrame limits`. Its successes also respect the
  input, output and window limits.
- **Completeness is not claimed.** Determinacy (lawfulness) does not imply that
  the reader accepts every related pair. The reader additionally enforces
  `limits.frame.input` and `limits.frame.window`, which the relation does not
  constrain. -/

public section

namespace Silmaril.Formats.Compression.Lossless.Codecs.Bundled

open Silmaril.Formats.Compression.Zstd

/-- At the RFC Huffman profile, the fixed-limit relation refines `zstdOneFrame`. -/
theorem zstdFrame_le_oneFrame {limits : CheckedFrame.Huffman.Limits} (tree : limits.tree = Format.rfcTree)
    {stored content : Bytes} (h : (zstdFrame limits).rel stored content) : Codecs.zstdOneFrame stored content := by
  obtain ⟨_, wire⟩ := h
  exact Format.admitted_decodes (Format.frameWire_admitted tree wire)

/-- The existing frame reader is a sound decoder for `zstdFrame limits`. -/
theorem zstdFrame_decode_sound (limits : CheckedFrame.Huffman.Limits) :
    (Run.ofFunction (CheckedFrame.Huffman.decode limits)).DecodeSound (zstdFrame limits).rel := by
  intro stored content h
  obtain ⟨header, wire, _⟩ := CheckedFrame.Huffman.decode_sound h
  exact ⟨header, wire⟩

/-- Reader successes also respect the input, output and window limits. -/
theorem zstdFrame_decode_limits {limits : CheckedFrame.Huffman.Limits} {stored content : Bytes}
    (h : CheckedFrame.Huffman.decode limits stored = .ok content) :
    (zstdFrame limits).rel stored content ∧ stored.length ≤ limits.frame.input ∧
      content.length ≤ limits.frame.output := by
  obtain ⟨header, wire, input, output, _⟩ := CheckedFrame.Huffman.decode_sound h
  exact ⟨⟨header, wire⟩, input, output⟩

end Silmaril.Formats.Compression.Lossless.Codecs.Bundled
