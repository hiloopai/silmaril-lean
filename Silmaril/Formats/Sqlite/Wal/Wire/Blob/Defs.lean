module

public import Silmaril.Formats.Sqlite.Wal.Wire.Thms
public import Silmaril.Formats.Sqlite.File.Image.Blob.Defs
import Silmaril.Proofs.Formats.Sqlite.Wal.Wire.Blob.Bounds

/-! The WAL, a recovered summary, a complete physical frame and the
visible database at a commit point have different byte interpretations. -/

@[expose] public section
namespace Silmaril.Formats.Sqlite.Wal

/-- Retain exactly the eight words, including malformed headers. -/
abbrev HeaderBytes := WireBytes headerSize (some ∘ Header.read)

instance : Blob.Image Header := ⟨fun h b => b.length = headerSize ∧ Header.read b.out = h⟩
instance : Blob.Image Log := ⟨fun l b => Wire.Valid b.out l⟩

namespace Wire
instance : Blob.Image Raw := Blob.imageOfBytes Raw.source
instance : Blob.Bytes Raw := Blob.Bytes.ofFn Raw.source
instance : Blob.DynSized Raw := Blob.DynSized.ofBytes

def Raw.codec : Blob.Codec Raw := ⟨Raw.source⟩
instance : Blob.Decoder Raw.codec := ⟨some ∘ Raw.mk, fun _ => rfl⟩

def Raw.headerBytes? (r : Raw) : Option HeaderBytes :=
  WireBytes.readAt? headerSize (some ∘ Header.read) r 0

/-- The enclosing WAL supplies both frame width and one-based address.
A complete frame may still have bad salts or a bad rolling checksum. -/
structure FrameAt (r : Raw) (k : Nat) where
  frame : Frame
  read : r.frame? k = some frame

def Raw.frameAt? (r : Raw) (k : Nat) : Option (FrameAt r k) :=
  (r.frame? k).pbind fun f e => some ⟨f, e⟩

namespace FrameAt
variable {r : Raw} {k : Nat}

instance : Silmaril.Image Frame (FrameAt r k) := .ofFn frame
instance : Canon Frame (FrameAt r k) := .ofFn frame

def span (_ : FrameAt r k) : Span :=
  ⟨frameOffset (Header.read r.source) k, frameSize (Header.read r.source)⟩

theorem fits (f : FrameAt r k) : f.span.Fits r.source.size :=
  Proofs.SqliteWal.frameFits f.read

def storage (f : FrameAt r k) : Blob.FixedBytes (frameSize (Header.read r.source)) :=
  (File.View.ofByteArray r.source).sliceBytes f.span f.fits

/-- Copy the 24-byte header directly from the WAL. -/
def headerBytes (f : FrameAt r k) : Blob.FixedBytes frameHeaderSize :=
  (File.View.ofByteArray r.source).sliceBytes ⟨f.span.start, frameHeaderSize⟩
    (le_trans (Nat.add_le_add_left (Nat.le_add_left _ _) _) f.fits)

def contents (f : FrameAt r k) : ByteArray := f.storage.data

instance : Blob.Image (FrameAt r k) := Blob.imageOfBytes contents
instance : Blob.Bytes (FrameAt r k) := Blob.Bytes.ofFn contents
instance : Blob.Sized (FrameAt r k) :=
  Blob.Sized.ofBytes (frameSize (Header.read r.source)) fun f => f.storage.size_eq
end FrameAt

instance : Blob.Image Frame := ⟨fun v b =>
  ∃ r k, ∃ f : FrameAt r k, f.frame = v ∧ Blob.IsImage f b⟩

namespace Checked

instance : Silmaril.Image Log Checked := .ofFn log
instance : Canon Log Checked := .ofFn log

def encode (c : Checked) : ByteArray := c.source
instance : Blob.Image Checked := Blob.imageOfBytes encode
instance : Blob.Bytes Checked := Blob.Bytes.ofFn encode
instance : Blob.DynSized Checked := Blob.DynSized.ofBytes

/-- A valid maximal prefix. Preserve every byte after that prefix. -/
def read? (maxBytes : Nat) (b : ByteArray) : Option Checked :=
  (recognize? maxBytes b).pbind fun l e =>
    some ⟨⟨b⟩, l, ((recognize?_iff _ _ _).mp e).2⟩

/-- Reject partial frames and checksum failures. No commit is required. -/
def readWhole? (maxBytes : Nat) (b : ByteArray) : Option Checked :=
  (read? maxBytes b).filter fun c => frameEnd c.log.header c.log.validFrames == b.size

def codec : Blob.Codec Checked := ⟨encode⟩

/-- Limit physical access to the validated prefix, including uncommitted frames. -/
def frameAt? (c : Checked) (k : Nat) : Option (FrameAt c.toRaw k) :=
  if 1 ≤ k ∧ k ≤ c.log.validFrames then c.toRaw.frameAt? k else none

end Checked
end Wire

/-- Only coherent snapshots have images. The image is a database at the
selected mark, not the WAL bytes. -/
instance : Blob.Image Snapshot := ⟨fun s b => s.Coherent ∧ s.image? = some b.out⟩

structure Snapshot.Visible where
  snapshot : Snapshot
  coherent : snapshot.Coherent

namespace Snapshot.Visible

instance : Silmaril.Image Snapshot Visible := .ofFn snapshot
instance : Canon Snapshot Visible := .ofFn snapshot

def contents (v : Visible) : ByteArray :=
  v.snapshot.image?.get (Option.isSome_iff_exists.mpr
    (v.coherent.image?_size.imp fun _ h => h.1))

theorem image?_eq (v : Visible) : v.snapshot.image? = some v.contents :=
  (Option.some_get _).symm

def size (v : Visible) : Nat := v.snapshot.size * v.snapshot.header.pageSize

theorem size_eq (v : Visible) : v.contents.size = v.size := by
  obtain ⟨b, hb, len⟩ := v.coherent.image?_size
  rw [Option.some.inj (v.image?_eq.symm.trans hb)]
  exact len

instance : Blob.Image Visible := Blob.imageOfBytes contents
instance : Blob.Bytes Visible := Blob.Bytes.ofFn contents
instance : Blob.DynSized Visible :=
  ⟨size, Blob.DynSized.ofBytes.inhabitedImage,
    fun {v _} h => (Blob.DynSized.ofBytes.size_eq h).trans v.size_eq⟩

end Snapshot.Visible

theorem Snapshot.baseCovers (s : Snapshot)
    (h : ∀ j < s.size, (j + 1) * s.header.pageSize ≤ s.base.size ∨
      (latest s.wal s.header s.mark (j + 1)).isSome) :
    BaseCovers s.wal s.header s.mark s.size s.base := Proofs.SqliteWal.covers s h

/-- Bound the visible size before checking the base for missing pages.
The caller is responsible for pairing this WAL with the correct base. -/
def Wire.Checked.visible? (c : Wire.Checked) (base : ByteArray) (maxBytes : Nat) :
    Option Snapshot.Visible :=
  let s := c.snapshot base
  if s.size * s.header.pageSize > maxBytes then none else
  if h : ∀ j < s.size, (j + 1) * s.header.pageSize ≤ s.base.size ∨
      (latest s.wal s.header s.mark (j + 1)).isSome then
    some ⟨s, c.coherent base (s.baseCovers h)⟩
  else none

end Silmaril.Formats.Sqlite.Wal
