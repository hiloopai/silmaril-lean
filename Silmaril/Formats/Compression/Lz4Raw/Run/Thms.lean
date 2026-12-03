module

public import Silmaril.Formats.Compression.Lz4Raw.Run.Defs
import Silmaril.Proofs.Formats.Compression.Lz4Raw.Run.Size

public section

namespace Silmaril.Formats.Compression.Lz4Raw.Run

/-- The measured length is exact without building the raw payload. -/
theorem encode_size (byte : UInt8) (count : Nat) : (encode byte count).length = encodedSize count :=
  Proofs.Formats.Compression.Lz4Raw.Run.encode_size byte count

end Silmaril.Formats.Compression.Lz4Raw.Run
