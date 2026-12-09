module

public import Silmaril.Formats.Compression.Zstd.Format.Defs
public import Silmaril.Formats.Compression.Zstd.CheckedFrame.Huffman.Defs
import Silmaril.Proofs.Formats.Compression.Zstd.Format

/-! The existing exact-frame reader is sound for the one-frame profile. Its
bounded results are `Admitted` under its own budget, and so `Decodes`.
Completeness is not stated. -/

public section

namespace Silmaril.Formats.Compression.Zstd.Format

/-- The header parser's result satisfies the declarative header grammar. -/
theorem parseHeader_wire {frameData rest : List UInt8} {header : Header}
    (parsed : parseHeader frameData = some (header, rest)) :
    ∃ headerBytes, frameData = headerBytes ++ rest ∧ HeaderWire headerBytes header :=
  Proofs.Formats.Compression.Zstd.Format.parseHeader_wire parsed

/-- The existing frame wire, at the RFC Huffman profile, is the frame
admitted under its output and command budgets. -/
theorem frameWire_admitted {limits : CheckedFrame.Huffman.Limits} (tree : limits.tree = rfcTree)
    {input output : List UInt8} {header : Header}
    (wire : CheckedFrame.Huffman.FrameWire limits input output header) :
    Admitted ⟨limits.frame.output, limits.commandsPerBlock⟩ input output header :=
  Proofs.Formats.Compression.Zstd.Format.frameWire_admitted tree wire

/-- Soundness of the exact-frame reader at the RFC Huffman profile. The
reader's input and window limits are reported separately. -/
theorem decode_decodes {limits : CheckedFrame.Huffman.Limits} (tree : limits.tree = rfcTree)
    {input output : List UInt8} (decoded : CheckedFrame.Huffman.decode limits input = .ok output) :
    ∃ header, Admitted ⟨limits.frame.output, limits.commandsPerBlock⟩ input output header ∧
      input.length ≤ limits.frame.input ∧ output.length ≤ limits.frame.output ∧
      header.windowSize ≤ limits.frame.window :=
  Proofs.Formats.Compression.Zstd.Format.decode_decodes tree decoded

theorem admitted_decodes {budget : Budget} {stored content : List UInt8} {header : Header}
    (admitted : Admitted budget stored content header) : Decodes stored content :=
  ⟨budget, header, admitted⟩

end Silmaril.Formats.Compression.Zstd.Format
