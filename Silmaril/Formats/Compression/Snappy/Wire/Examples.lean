module

public import Silmaril.Formats.Compression.Snappy.Wire.Defs
import Silmaril.Proofs.Formats.Compression.Snappy.WireExamples

/-! Kernel-checked upstream blocks under the independent grammar and denotation.

Both stored blocks are Google Snappy 1.2.2 writer output for the `repeat-70` and
`binary-80` generators of `scripts/snappy-oracle/check.py`. Their SHA-256
fingerprints are recorded in `docs/projects/databases/parquet-raw-snappy.md`. `repeat-70`
is a one-byte literal followed by a 2-byte-offset copy of length 64 and offset
1, which overlaps its own output, and a 1-byte-offset copy of length 5. -/

public section

namespace Silmaril.Formats.Compression.Snappy.Wire

theorem repeat70_decodes : Decodes [0x46, 0, 0x61, 0xfe, 1, 0, 5, 1] (List.replicate 70 0x61) :=
  Proofs.Formats.Compression.Snappy.WireExamples.repeat70

theorem binary80_decodes :
    Decodes ([0x50, 0xf0, 0x4f] ++ (List.range 80).map UInt8.ofNat) ((List.range 80).map UInt8.ofNat) :=
  Proofs.Formats.Compression.Snappy.WireExamples.binary80

end Silmaril.Formats.Compression.Snappy.Wire
