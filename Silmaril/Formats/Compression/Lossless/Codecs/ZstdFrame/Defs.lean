module

public import Silmaril.Formats.Compression.Lossless.Core.Defs
public import Silmaril.Formats.Compression.Zstd.CheckedFrame.Huffman.Thms

/-! # Dictionary-free Zstandard frames at fixed limits, as a lawful code

`zstdFrame limits : Lossless Bytes` relates stored bytes to the content of
**exactly one** standard Zstandard frame (RFC 8878 §3.1.1) with **no
dictionary** (`Dictionary_ID` absent or zero). The block wire is checked at
the explicit `limits`:

- `limits.frame.output`: an output budget;
- `limits.commandsPerBlock`: a per-block sequence-command budget;
- `limits.tree`: the Huffman tree-description profile.

The relation is #9739's `CheckedFrame.Huffman.FrameWire limits` with the
header existentially quantified. Lawfulness is its unconditional determinacy
`FrameWire.unique`. Skippable frames, concatenated frames, trailing bytes and
dictionaries are outside the relation. The frame reader's additional input
and window limits (`limits.frame.input`, `limits.frame.window`) are not part
of the relation; they appear only in reader soundness.

**Relation to the other Zstandard relations.**

- `Codecs.zstdOneFrame` (`Zstd.Format.Decodes`, also Parquet's ZSTD table
  entry) admits one dictionary-free frame under *some* finite budget at the
  RFC Huffman profile. At `limits.tree = rfcTree`, `zstdFrame limits` is
  contained in it (`Thms.zstdFrame_le_oneFrame`). The converse is not proved.
  The lawfulness of `zstdOneFrame` itself stays open, because determinacy is
  known only at fixed limits. `zstdFrame` is the narrower, bundled relation and
  does not replace it.
- Feather V2's ZSTD buffers use the same `FrameWire` at configured limits,
  together with a window bound. -/

@[expose] public section

namespace Silmaril.Formats.Compression.Lossless.Codecs.Bundled

open Silmaril.Formats.Compression.Zstd

/-- One dictionary-free Zstandard frame at fixed limits, as a lawful code. -/
def zstdFrame (limits : CheckedFrame.Huffman.Limits) : Lossless Bytes :=
  ⟨fun stored content => ∃ header, CheckedFrame.Huffman.FrameWire limits stored content header,
    fun ⟨_, h⟩ ⟨_, h'⟩ => (CheckedFrame.Huffman.FrameWire.unique h h').1⟩

end Silmaril.Formats.Compression.Lossless.Codecs.Bundled
