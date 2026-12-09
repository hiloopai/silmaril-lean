module

public import Silmaril.Formats.Compression.Lz4Frame.Multi.Defs
import Silmaril.Proofs.Formats.Compression.Lz4Frame.Multi.Sound

public section

namespace Silmaril.Formats.Compression.Lz4Frame.Multi

/-- Success recovers the exact original envelope and concatenates its
independently decoded blocks in order, within the stated bounds. -/
theorem decode_sound {bounds : Bounds} {input out : List UInt8}
    (success : decode bounds input = .ok out) : Wire bounds input out :=
  Proofs.Formats.Compression.Lz4Frame.Multi.decode_sound success

/-- The measured count is exact and shares the same byte and block bounds. -/
theorem decodeCounted_sound {bounds : Bounds} {input out : List UInt8} {count : Nat}
    (success : decodeCounted bounds input = .ok (count, out)) : CountedWire bounds input count out :=
  Proofs.Formats.Compression.Lz4Frame.Multi.decodeCounted_sound success

end Silmaril.Formats.Compression.Lz4Frame.Multi
