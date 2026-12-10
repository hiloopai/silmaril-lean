module

public import Silmaril.Machine.ArchFragment.X86.StateImage.Codec
import Silmaril.Proofs.Machine.ArchFragment.X86.StateImage.Codec

public section

namespace Silmaril.Machine.ArchFragment.X86.StateImage

theorem decode_encode {l : Layout} (x : Image l) : decode? l x.encode = some x :=
  Proofs.Machine.ArchFragment.X86.StateImage.decode_encode x

theorem encode_decode (l : Layout) (bs : List UInt8) :
    (decode? l bs).map Image.encode = if bs.length = l.size then some bs else none :=
  Proofs.Machine.ArchFragment.X86.StateImage.encode_decode l bs

end Silmaril.Machine.ArchFragment.X86.StateImage
