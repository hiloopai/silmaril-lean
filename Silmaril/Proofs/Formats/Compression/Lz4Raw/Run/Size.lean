module

public import Silmaril.Formats.Compression.Lz4Raw.Run.Defs

public section

namespace Silmaril.Proofs.Formats.Compression.Lz4Raw.Run

open Silmaril.Formats.Compression.Lz4Raw (encodeExtension encodeLiteral)
open Silmaril.Formats.Compression.Lz4Raw.Run

theorem encode_size (byte : UInt8) (count : Nat) : (encode byte count).length = encodedSize count := by
  by_cases short : count < 25
  · have nibble : count - 10 < 15 := by omega
    simp [encode, encodedSize, encodeLiteral, short, nibble]
  · have nibble : ¬ count - 10 < 15 := by omega
    simp [encode, encodedSize, encodeLiteral, encodeExtension, short, nibble]
    omega

end Silmaril.Proofs.Formats.Compression.Lz4Raw.Run
