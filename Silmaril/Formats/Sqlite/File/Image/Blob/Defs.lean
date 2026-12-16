module

public import Silmaril.Formats.Sqlite.File.Thms
public import Silmaril.Formats.Sqlite.File.View.Blob.Defs
public import Silmaril.Formats.Sqlite.File.Header.Count.Thms
public import Silmaril.Prelude.Blob.Bytemuck.Defs
public import Silmaril.Prelude.Blob.Codec.Defs

/-! Physical SQLite images. The parser need not be an inverse on interpreted
values. Its successful input, including ignored bytes, is the representation. -/

@[expose] public section
namespace Silmaril.Formats.Sqlite

/-- Exact bytes together with their interpretation under a fixed reader.
The reader may close over geometry, page number and other decoding context. -/
structure WireBytes {α : Type} (n : Nat) (read : ByteArray → Option α)
    extends Blob.FixedBytes n where
  value : α
  decoded : read data = some value

namespace WireBytes

variable {α : Type} {n : Nat} {read : ByteArray → Option α}

def encode (x : WireBytes n read) : ByteArray := x.data

instance : Blob.Image (WireBytes n read) := Blob.imageOfBytes encode
instance : Blob.Bytes (WireBytes n read) := Blob.Bytes.ofFn encode
instance : Blob.Sized (WireBytes n read) := Blob.Sized.ofBytes n fun x => x.size_eq

/-- Check length before running the reader. -/
def decode? (n : Nat) (read : ByteArray → Option α) (b : ByteArray) :
    Option (WireBytes n read) :=
  if h : b.size = n then (read b).pbind fun v hv => some ⟨⟨b, h⟩, v, hv⟩ else none

def codec (n : Nat) (read : ByteArray → Option α) : Blob.Codec (WireBytes n read) :=
  ⟨encode⟩

def readAt? {S : Type _} [Blob.Image S] [Blob.Bytes S] (n : Nat)
    (read : ByteArray → Option α) (s : S) (start : Nat) : Option (WireBytes n read) :=
  (Blob.segment? ⟨start, n⟩ (Blob.bytes s)).bind (decode? n read)

end WireBytes

namespace File

/-- Copy just this span, even when the view shares a much larger file. -/
def View.sliceBytes (v : View) (s : Silmaril.Span) (h : s.Fits v.length) :
    Blob.FixedBytes s.length :=
  let slice : View := ⟨v.source, v.start + s.start, s.length, by
    have := v.bounded
    unfold Silmaril.Span.Fits Silmaril.Span.stop at h
    omega⟩
  ⟨slice.materialize.data, slice.materialize_length⟩

instance : Blob.Image Image := Blob.imageOfBytes (Bytes.data ∘ Image.source)
instance : Blob.Bytes Image := Blob.Bytes.ofFn (Bytes.data ∘ Image.source)
instance : Blob.DynSized Image := Blob.DynSized.ofBytes

/-- Materialize one address under the logical count, with its physical width.
Works equally for freelist, map, lock-byte and overflow pages. -/
def Image.pageBytes? (i : Image) (n : Nat) : Option (Blob.FixedBytes i.header.pageSize) :=
  (i.page? n).pbind fun v e =>
    some ⟨Blob.bytes v, v.materialize_length.trans (Image.page?_spec _ _ _ e).2.2.2.2⟩

def DatabaseFile.contents : DatabaseFile → ByteArray
  | .empty => ByteArray.empty
  | .initialized i => Blob.bytes i

instance : Blob.Image DatabaseFile := Blob.imageOfBytes DatabaseFile.contents
instance : Blob.Bytes DatabaseFile := Blob.Bytes.ofFn DatabaseFile.contents
instance : Blob.DynSized DatabaseFile := Blob.DynSized.ofBytes

/-- Initialized database admitted by the header and count checks.
This does not certify the contents of every page. -/
structure Image.Checked where
  image : Image
  parsed : parse? image.source = some image

namespace Image.Checked

instance : Silmaril.Image Image Checked := .ofFn image
instance : Canon Image Checked := .ofFn image

def encode (x : Checked) : ByteArray := x.image.source.data

instance : Blob.Image Checked := Blob.imageOfBytes encode
instance : Blob.Bytes Checked := Blob.Bytes.ofFn encode
instance : Blob.DynSized Checked := Blob.DynSized.ofBytes

def decode? (b : ByteArray) : Option Checked :=
  (parse? ⟨b⟩).pbind fun i h =>
    some ⟨i, ((parse?_counts_iff _ _).mp h).1 ▸ h⟩

def codec : Blob.Codec Checked := ⟨encode⟩

end Image.Checked
end File
end Silmaril.Formats.Sqlite
