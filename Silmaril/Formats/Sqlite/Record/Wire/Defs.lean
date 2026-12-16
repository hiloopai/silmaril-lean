module

public import Silmaril.Formats.Sqlite.Snapshot.Defs
public import Silmaril.Formats.Sqlite.File.View.Blob.Defs
public import Silmaril.Formats.Sqlite.Record.Raw.Defs

/-! Persistent record images. The extent excludes cell framing and overflow links. -/

@[expose] public section
namespace Silmaril.Formats.Sqlite.Record

instance : Blob.Image Parsed := Blob.imageOfBytes (Blob.bytes ∘ Parsed.source)
instance : Blob.Bytes Parsed := Blob.Bytes.ofFn (Blob.bytes ∘ Parsed.source)
instance : Blob.DynSized Parsed :=
  ⟨fun r => r.source.length, Blob.DynSized.ofBytes.inhabitedImage,
    fun h => (Blob.DynSized.ofBytes.size_eq h).trans (File.View.materialize_length _)⟩

/-- The column image is just its payload. Its serial code lives in the header. -/
instance : Blob.Image Column := Blob.imageOfBytes (Blob.bytes ∘ Column.payload)
instance : Blob.Bytes Column := Blob.Bytes.ofFn (Blob.bytes ∘ Column.payload)
instance : Blob.DynSized Column :=
  ⟨fun c => c.payload.length, Blob.DynSized.ofBytes.inhabitedImage,
    fun h => (Blob.DynSized.ofBytes.size_eq h).trans (File.View.materialize_length _)⟩

namespace Wire

def record? (data : ByteArray) := parse? (.ofByteArray data)
abbrev RecordSnapshot := Snapshot record?

instance : Image Parsed RecordSnapshot := Image.ofFn Snapshot.value
instance : Canon Parsed RecordSnapshot := Canon.ofFn Snapshot.value

def persistent (code : Nat) : Bool :=
  match serialType code with
  | .reserved _ => false
  | _ => true

/-- Exactly one persistent serial-type varint, including readable overlong forms. -/
def serial? (data : ByteArray) : Option SerialType := do
  let (code, stop) ← Varint.readNat? (.ofByteArray data) 0
  guard (stop == data.size && persistent code)
  return serialType code

/-- Header alone, including its own size varint. No payload validation. -/
def header? (data : ByteArray) : Option (List Nat) := do
  let source := File.View.ofByteArray data
  let (size, first) ← Varint.readNat? source 0
  guard (first ≤ size ∧ size = data.size)
  let codes ← headerAux? source size size first
  guard (codes.all persistent)
  return codes

/-- Decode payload bytes under the *external* serial code. -/
def payload? (code : Nat) (data : ByteArray) : Option RawValue :=
  if code < 2^64 ∧ data.size = (serialType code).width then
    (Column.mk code (.ofByteArray data)).rawValue?
  else none

abbrev SerialSnapshot := Snapshot serial?
abbrev HeaderSnapshot := Snapshot header?
abbrev PayloadSnapshot (code : Nat) := Snapshot (payload? code)

instance : Blob.Image SerialType := Sources.image serial?

/-- The record parser checks the header boundary before admitting this slice. -/
def RecordSnapshot.headerBytes (s : RecordSnapshot) : ByteArray :=
  s.data.extract 0 s.value.headerSize

end Wire
end Silmaril.Formats.Sqlite.Record
