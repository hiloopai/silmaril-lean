module

public import Silmaril.Formats.Compression.Lz4Frame.Defs
import Silmaril.Proofs.Formats.Compression.Lz4Frame.Sound

public section

namespace Silmaril.Formats.Compression.Lz4Frame

/-- Successful decoding realizes the exact checked envelope and output bytes. -/
theorem decode_sound {bounds : Bounds} {input out : List UInt8}
    (success : decode bounds input = .ok out) : Wire bounds input out :=
  Proofs.Formats.Compression.Lz4Frame.decode_sound success

end Silmaril.Formats.Compression.Lz4Frame
