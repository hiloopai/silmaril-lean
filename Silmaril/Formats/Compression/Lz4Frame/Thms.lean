module

public import Silmaril.Formats.Compression.Lz4Frame.Defs
import Silmaril.Proofs.Formats.Compression.Lz4Frame.Sound
import Silmaril.Proofs.Formats.Compression.Lz4Frame.Complete

public section

namespace Silmaril.Formats.Compression.Lz4Frame

/-- Successful decoding realizes the exact checked envelope and output bytes. -/
theorem decode_sound {bounds : Bounds} {input out : List UInt8}
    (success : decode bounds input = .ok out) : Wire bounds input out :=
  Proofs.Formats.Compression.Lz4Frame.decode_sound success

/-- Every frame in the wire relation is decoded, to exactly its related output. -/
theorem decode_complete {bounds : Bounds} {input out : List UInt8}
    (wire : Wire bounds input out) : decode bounds input = .ok out :=
  Proofs.Formats.Compression.Lz4Frame.Complete.decode_complete wire

theorem decode_eq_ok_iff {bounds : Bounds} {input out : List UInt8} :
    decode bounds input = .ok out ↔ Wire bounds input out :=
  ⟨decode_sound, decode_complete⟩

end Silmaril.Formats.Compression.Lz4Frame
