module

public import Silmaril.Formats.Sqlite.Wal.Wire.Blob.Defs
public import Silmaril.Formats.Sqlite.File.Image.Blob.Thms
public import Silmaril.Prelude.Blob.Length.Defs
import Silmaril.Proofs.Formats.Sqlite.Wal.Wire.Blob.Reads

/-! Exact physical reads and separate WAL recovery and visibility guarantees. -/

public section
namespace Silmaril.Formats.Sqlite.Wal

theorem HeaderBytes.image (h : HeaderBytes) : Blob.IsImage h.value (Blob.toBlob h) := by
  change (Blob.ofBytes h.data).length = headerSize ∧ Header.read (Blob.ofBytes h.data).out = _
  rw [Blob.out_ofBytes, Blob.length_ofBytes]
  exact ⟨h.size_eq, Option.some.inj h.decoded⟩

namespace Wire
variable {r : Raw} {k : Nat}

theorem Raw.headerBytes?_iff (h : HeaderBytes) :
    r.headerBytes? = some h ↔ Blob.ReadBoth (Blob.segment ⟨0, headerSize⟩) r h :=
  WireBytes.readAt?_iff r 0 h

theorem Raw.headerBytes?_value {x : HeaderBytes} (h : r.headerBytes? = some x) :
    r.header? = some x.value := Proofs.SqliteWal.headerValue h

theorem FrameAt.readBoth_header (f : FrameAt r k) :
    Blob.ReadBoth (Blob.segment ⟨0, frameHeaderSize⟩) f f.headerBytes :=
  Proofs.SqliteWal.frameHeaderRead f

theorem FrameAt.readBoth_page (f : FrameAt r k) :
    Blob.ReadBoth (Blob.segment ⟨frameHeaderSize, (Header.read r.source).pageSize⟩)
      f f.frame.page := Proofs.SqliteWal.framePageRead f

@[simp] theorem FrameAt.reread (f : FrameAt r k) : r.frameAt? k = some f :=
  Option.pbind_eq_some_iff.mpr ⟨f.frame, f.read, rfl⟩

theorem FrameAt.readBoth (f : FrameAt r k) : Blob.ReadBoth (Blob.segment f.span) r f := by
  rw [Blob.readBoth_segment_iff, Blob.segment?, ite_eq_left (show f.span.Fits (Blob.bytes r).size from f.fits)]
  change some (r.source.extract _ _) = some (r.source.extract (0 + f.span.start) (0 + f.span.start + f.span.length))
  rw [Nat.zero_add, Span.stop]

theorem FrameAt.image (f : FrameAt r k) : Blob.IsImage f.frame (Blob.toBlob f) :=
  ⟨r, k, f, rfl, rfl⟩

namespace Checked

theorem log_image (c : Checked) : Blob.IsImage c.log (Blob.toBlob c) := by
  change Valid (Blob.ofBytes c.source).out c.log
  rw [Blob.out_ofBytes]; exact c.valid

theorem read?_iff (budget : Nat) (b : ByteArray) (c : Checked) :
    read? budget b = some c ↔ b = c.source ∧ b.size ≤ budget :=
  Proofs.SqliteWal.admitted budget b c

theorem valid_iff (b : ByteArray) :
    Silmaril.Valid Checked (Blob.ofBytes b) ↔ ∃ l, Valid b l :=
  ⟨fun ⟨⟨c, h⟩⟩ => (Blob.ofBytes_inj.mp h) ▸ ⟨c.log, c.valid⟩,
    fun ⟨l, h⟩ => ⟨⟨⟨⟨b⟩, l, h⟩, rfl⟩⟩⟩

theorem readWhole?_iff (budget : Nat) (b : ByteArray) (c : Checked) :
    readWhole? budget b = some c ↔
      b = c.source ∧ b.size ≤ budget ∧ frameEnd c.log.header c.log.validFrames = b.size := by
  simp [readWhole?, Option.filter_eq_some_iff, read?_iff, and_assoc]

instance : Blob.Decoder codec :=
  ⟨fun b => read? b.size b, fun c => (read?_iff _ _ c).mpr ⟨rfl, Nat.le_refl _⟩⟩

instance : Silmaril.Header.Faithful Checked :=
  ⟨fun h => Blob.Decoder.encode_injective (codec := codec) (Blob.ofBytes_inj.mp h)⟩

theorem frameAt?_valid {c : Checked} {f : FrameAt c.toRaw k} (e : c.frameAt? k = some f) :
    FrameValid c.source c.log.header k := by
  unfold frameAt? at e
  split at e
  · rename_i h; exact c.valid.2.2.2.2.1.1 k h.1 h.2
  · contradiction

theorem visible?_snapshot (c : Checked) (base : ByteArray) (budget : Nat) {v : Snapshot.Visible}
    (h : c.visible? base budget = some v) : v.snapshot = c.snapshot base := by
  unfold visible? at h
  dsimp only at h
  split at h <;> first | contradiction | (split at h <;> cases h; rfl)

theorem visible?_iff (c : Checked) (base : ByteArray) (budget : Nat) :
    (c.visible? base budget).isSome ↔ (c.snapshot base).Coherent ∧
      (c.snapshot base).size * c.log.header.pageSize ≤ budget :=
  Proofs.SqliteWal.visible_iff c base budget

end Checked
end Wire

theorem Snapshot.Visible.canonical (v : Visible) :
    Blob.CanonImage v.snapshot (Blob.toBlob v) :=
  Proofs.SqliteWal.visible v

theorem Snapshot.hasImage_iff (s : Snapshot) : Blob.HasImage s ↔ s.Coherent :=
  ⟨fun ⟨_, h⟩ => h.1, fun h => ⟨⟨_, (Snapshot.Visible.mk s h).canonical.mem⟩⟩⟩

end Silmaril.Formats.Sqlite.Wal
