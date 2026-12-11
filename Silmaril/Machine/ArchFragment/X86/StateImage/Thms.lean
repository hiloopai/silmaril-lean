module

public import Silmaril.Machine.ArchFragment.X86.StateImage.Codec
import Silmaril.Proofs.Machine.ArchFragment.X86.StateImage.Codec
import Silmaril.Proofs.Machine.ArchFragment.X86.StateImage.Spans

public section

namespace Silmaril.Machine.ArchFragment.X86.StateImage

theorem spans_bounded (l : Layout) (s : Nat × Field) (h : s ∈ l.spans) :
    s.1 + s.2.size ≤ l.size := by
  simpa [Layout.size] using (Proofs.Machine.ArchFragment.X86.StateImage.bounded l.fields 0 s h).2

theorem spans_ordered (l : Layout) :
    l.spans.Pairwise (fun a b => a.1 + a.2.size ≤ b.1) :=
  Proofs.Machine.ArchFragment.X86.StateImage.ordered l.fields 0

theorem decode_encode {l : Layout} (x : Image l) : decode? l x.encode = some x :=
  Proofs.Machine.ArchFragment.X86.StateImage.decode_encode x

theorem encode_decode (l : Layout) (bs : List UInt8) :
    (decode? l bs).map Image.encode = if bs.length = l.size then some bs else none :=
  Proofs.Machine.ArchFragment.X86.StateImage.encode_decode l bs

end Silmaril.Machine.ArchFragment.X86.StateImage
