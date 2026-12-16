module

public import Silmaril.Formats.Compression.Gzip.Wire.Defs

@[expose] public section

namespace Silmaril.Formats.Compression.Gzip.Wire

private theorem readFixed {S T : Type} {L : StructLayout.Static S} {f : S → T}
    [Blob.Image T] [StructLayout.Representative T] [Blob.Bytes T] [Blob.Decoder (ByteStruct.codec T)]
    (g : StructLayout.Getter L f) (x : S) : g.read? () (L.encode x) = some (f x) :=
  g.read_encode x

theorem FixedHeader.read_encode (x : FixedHeader) :
    FixedHeader.read? (FixedHeader.byteLayout.encode x) = some x := by
  simp [FixedHeader.read?, readFixed]

theorem ExtraHeader.read_encode (x : ExtraHeader) :
    ExtraHeader.read? (ExtraHeader.byteLayout.encode x) = some x := by
  simp [ExtraHeader.read?, readFixed]

theorem Trailer.read_encode (x : Trailer) :
    Trailer.read? (Trailer.byteLayout.encode x) = some x := by
  simp [Trailer.read?, readFixed]

theorem Member.payload_fits {n : Nat} (m : Member n) : m.payload.Fits n :=
  Nat.le_trans (Nat.le_add_right _ _) m.endsAt.le

theorem member_widths :
    FixedHeader.defaultLayout.size = 10 ∧ ExtraHeader.defaultLayout.size = 4 ∧
      Trailer.defaultLayout.size = 8 := by decide +kernel

end Silmaril.Formats.Compression.Gzip.Wire
