module

public import Silmaril.Formats.Zip.Defs

@[expose] public section

namespace Silmaril.Formats.Zip

private theorem readFixed {S T : Type} {L : StructLayout.Static S} {f : S → T}
    [Blob.Image T] [StructLayout.Representative T] [Blob.Bytes T] [Blob.Decoder (ByteStruct.codec T)]
    (g : StructLayout.Getter L f) (x : S) : g.read? () (L.encode x) = some (f x) :=
  g.read_encode x

theorem LocalHeader.read_encode (x : LocalHeader) :
    LocalHeader.read? (LocalHeader.byteLayout.encode x) = some x := by
  simp [LocalHeader.read?, readFixed]

theorem CentralHeader.read_encode (x : CentralHeader) :
    CentralHeader.read? (CentralHeader.byteLayout.encode x) = some x := by
  simp [CentralHeader.read?, readFixed]

theorem EndRecord.read_encode (x : EndRecord) :
    EndRecord.read? (EndRecord.byteLayout.encode x) = some x := by
  simp [EndRecord.read?, readFixed]

theorem End64.read_encode (x : End64) :
    End64.read? (End64.byteLayout.encode x) = some x := by
  simp [End64.read?, readFixed]

theorem Locator64.read_encode (x : Locator64) :
    Locator64.read? (Locator64.byteLayout.encode x) = some x := by
  simp [Locator64.read?, readFixed]

theorem ExtraHeader.read_encode (x : ExtraHeader) :
    ExtraHeader.read? (ExtraHeader.byteLayout.encode x) = some x := by
  simp [ExtraHeader.read?, readFixed]

theorem SectorHeader64.read_encode (x : SectorHeader64) :
    SectorHeader64.read? (SectorHeader64.byteLayout.encode x) = some x := by
  simp [SectorHeader64.read?, readFixed]

theorem DigitalSignature.read_encode (x : DigitalSignature) :
    DigitalSignature.read? (DigitalSignature.byteLayout.encode x) = some x := by
  simp [DigitalSignature.read?, readFixed]

theorem ArchiveExtraHeader.read_encode (x : ArchiveExtraHeader) :
    ArchiveExtraHeader.read? (ArchiveExtraHeader.byteLayout.encode x) = some x := by
  simp [ArchiveExtraHeader.read?, readFixed]

theorem Sizes64.read_encode (x : Sizes64) :
    Sizes64.read? (Sizes64.byteLayout.encode x) = some x := by
  simp [Sizes64.read?, readFixed]

theorem Descriptor32.read_encode (x : Descriptor32) :
    Descriptor32.read? (Descriptor32.byteLayout.encode x) = some x := by
  simp [Descriptor32.read?, readFixed]

theorem Descriptor64.read_encode (x : Descriptor64) :
    Descriptor64.read? (Descriptor64.byteLayout.encode x) = some x := by
  simp [Descriptor64.read?, readFixed]

theorem SignedDescriptor32.read_encode (x : SignedDescriptor32) :
    SignedDescriptor32.read? (SignedDescriptor32.byteLayout.encode x) = some x := by
  simp [SignedDescriptor32.read?, readFixed]

theorem SignedDescriptor64.read_encode (x : SignedDescriptor64) :
    SignedDescriptor64.read? (SignedDescriptor64.byteLayout.encode x) = some x := by
  simp [SignedDescriptor64.read?, readFixed]

theorem UnicodeHeader.read_encode (x : UnicodeHeader) :
    UnicodeHeader.read? (UnicodeHeader.byteLayout.encode x) = some x := by
  simp [UnicodeHeader.read?, readFixed]

theorem NtfsTimes.read_encode (x : NtfsTimes) :
    NtfsTimes.read? (NtfsTimes.byteLayout.encode x) = some x := by
  simp [NtfsTimes.read?, readFixed]

theorem Archive.payload_fits {n : Nat} (a : Archive n) (e : Entry a.tail.directory.start) :
    e.payload.Fits n :=
  Nat.le_trans e.fits (Nat.le_trans (Nat.le_add_right _ _) a.tail.fits)

theorem CentralHeader.offset_position :
    CentralHeader.defaultLayout.offset CentralHeader.field.localOffset = 42 := by decide +kernel

theorem Descriptor.bytes_size (d : Descriptor) :
    d.bytes.size = match d with
      | .bare32 _ => 12
      | .bare64 _ => 20
      | .signed32 _ => 16
      | .signed64 _ => 24 := by
  cases d <;> rename_i x <;> exact Blob.bytes_size x

theorem descriptor_widths :
    [Descriptor32.defaultLayout.size, SignedDescriptor32.defaultLayout.size,
     Descriptor64.defaultLayout.size, SignedDescriptor64.defaultLayout.size] = [12, 16, 20, 24] :=
  by decide +kernel

end Silmaril.Formats.Zip
