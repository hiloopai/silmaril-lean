module
import Silmaril.Formats.Sqlite.Wal.Wire.Blob.Representation
meta import Silmaril.Formats.Sqlite.Wal.Wire.Blob.Representation
meta import Silmaril.Data.IncludeBytes

/-! Byte-for-byte comparison with independent stock SQLite checkpoints. -/

namespace Silmaril.Formats.Sqlite.Wal
open Wire

example (h : HeaderBytes) : FinBlob 32 := h
example (h : HeaderBytes) : Blob.HasLen h 32 := inferInstance
example {r : Raw} {k : Nat} (f : FrameAt r k) : FinBlob 24 := f.headerBytes
example {r : Raw} {k : Nat} (f : FrameAt r k) : Blob.HasLen f.headerBytes 24 := inferInstance
example {r : Raw} {k : Nat} (f : FrameAt r k) : FinBlob (frameSize (Header.read r.source)) := f
example (v : Snapshot.Visible) : KnownBlob := v
example : LayoutRep.Selector (HasDynamicLayoutRep.model (T := Checked)) := inferInstance
example (c : Checked) : Blob.Decoder.decode? Checked.codec (Blob.bytes c) = some c :=
  Blob.Decoder.roundtrip (codec := Checked.codec) c
example (s : Snapshot) (bad : ¬ s.Coherent) : ¬ Blob.HasImage s :=
  fun h => bad (s.hasImage_iff.mp h)
example : True := by
  fail_if_success have := (inferInstance : BlobLike Log)
  fail_if_success have := (inferInstance : Blob.Bytes Snapshot)
  fail_if_success have := (inferInstance : Blob.Sized Checked)
  trivial

private meta def commit := include_bytes "../../Fixtures/data/commit.db-wal"
private meta def restart := include_bytes "../../Fixtures/data/restart.db-wal"

private meta def checkpoint (base wal expected : ByteArray) (whole : Bool) : Option Bool := do
  let c ← Checked.read? wal.size wal
  let v ← c.visible? base expected.size
  let hdr ← c.toRaw.headerBytes?
  guard (hdr.value == c.log.header && Blob.bytes hdr == wal.extract 0 32)
  for j in List.range c.log.validFrames do
    let f ← c.frameAt? (j + 1)
    guard (Blob.bytes f == wal.extract f.span.start f.span.stop)
    guard (Blob.bytes f.headerBytes == wal.extract f.span.start (f.span.start + 24))
    guard ((Blob.bytes f).extract 0 24 == Blob.bytes f.headerBytes)
    guard ((Blob.bytes f).extract 24 f.span.length == Blob.bytes f.frame.page)
  return Blob.bytes c == wal && Blob.bytes v == expected && Blob.byteLength v == expected.size &&
    (Checked.readWhole? wal.size wal).isSome == whole &&
    (c.frameAt? 0).isNone && (c.frameAt? (c.log.validFrames+1)).isNone &&
    (c.visible? base (expected.size - 1)).isNone && (Checked.read? (wal.size - 1) wal).isNone

#guard checkpoint (include_bytes "../../Fixtures/data/commit.db") commit
  (include_bytes "../../Fixtures/data/commit.checkpointed.db") true == some true

-- Stale, physically complete frames remain after the first salt failure.
#guard checkpoint (include_bytes "../../Fixtures/data/restart.db") restart
  (include_bytes "../../Fixtures/data/restart.checkpointed.db") false == some true
#guard (Checked.read? restart.size restart).any fun c =>
  (c.toRaw.frameAt? 2).isSome && (c.frameAt? 2).isNone && (c.visible? .empty 3584).isNone

-- A whole WAL may include uncommitted frames. VACUUM may shrink the visible image.
#guard checkpoint (include_bytes "../../Fixtures/data/spill.db")
  (include_bytes "../../Fixtures/data/spill.db-wal")
  (include_bytes "../../Fixtures/data/spill.checkpointed.db") true == some true
#guard checkpoint (include_bytes "../../Fixtures/data/vacuum.db")
  (include_bytes "../../Fixtures/data/vacuum.db-wal")
  (include_bytes "../../Fixtures/data/vacuum.checkpointed.db") true == some true

private meta def header := commit.extract 0 32
#guard (Checked.readWhole? 32 header).isSome
#guard (Checked.read? 32 (header.set! 0 0)).isNone
#guard (Raw.mk (header.set! 0 0)).headerBytes?.isSome
#guard (Raw.mk (header.extract 0 31)).headerBytes?.isNone
#guard (Checked.read? 32 (header.extract 0 31)).isNone

-- One recovered summary can have different physical inputs.
private meta def torn := commit ++ ⟨#[165]⟩
#guard (Checked.read? torn.size torn).any fun c =>
  Blob.bytes c == torn && recognize? commit.size commit == some c.log &&
    (Checked.readWhole? torn.size torn).isNone

private meta def changed := commit.set! 56 (commit[56]! ^^^ 1)
#guard (Checked.read? changed.size changed).any fun c =>
  c.log.validFrames == 0 && Blob.bytes c == changed && (c.frameAt? 1).isNone &&
    (Checked.readWhole? changed.size changed).isNone

end Silmaril.Formats.Sqlite.Wal
