module

public import Silmaril.Formats.Sqlite.Record.Wire.Defs
public import Silmaril.Formats.Sqlite.Snapshot.Thms
public import Silmaril.Formats.Sqlite.Record.Layout.Thms
import Silmaril.Proofs.Formats.Sqlite.Record.Wire.Header
import Silmaril.Formats.Sqlite.Varint.Thms
import Silmaril.Prelude.Header.Thms

/-! Byte identity, sizes and checked subreads of persistent records. -/

public section
namespace Silmaril.Formats.Sqlite.Record

theorem Parsed.readBoth_source (r : Parsed) :
    Blob.ReadBoth (Blob.segment ⟨r.source.start, r.source.length⟩) r.source.source r :=
  (Blob.readBoth_segment_iff _ _ _).mpr ((Blob.readBoth_segment_iff _ _ r.source).mp r.source.readBoth_source)

theorem Column.readBoth_source (c : Column) :
    Blob.ReadBoth (Blob.segment ⟨c.payload.start, c.payload.length⟩) c.payload.source c :=
  (Blob.readBoth_segment_iff _ _ _).mpr ((Blob.readBoth_segment_iff _ _ c.payload).mp c.payload.readBoth_source)

namespace Wire

theorem serial?_iff (data : ByteArray) (t : SerialType) :
    serial? data = some t ↔ ∃ code, Varint.readNat? (.ofByteArray data) 0 = some (code, data.size) ∧
      persistent code ∧ serialType code = t := by
  simp [serial?, bind, Option.bind_eq_some_iff, guard, and_assoc]
  exact ⟨fun ⟨c, _, h, e, v, k⟩ => ⟨c, e ▸ h, v, k⟩, fun ⟨c, h, v, k⟩ => ⟨c, _, h, rfl, v, k⟩⟩

theorem SerialSnapshot.size_bounds (s : SerialSnapshot) : 0 < s.data.size ∧ s.data.size ≤ 9 := by
  obtain ⟨code, h, _⟩ := (serial?_iff _ _).1 s.accepted
  exact Varint.readAux?_progress _ _ _ _ _ _ h

theorem payload?_iff (code : Nat) (data : ByteArray) (v : RawValue) :
    payload? code data = some v ↔ code < 2^64 ∧ data.size = (serialType code).width ∧
      (Column.mk code (.ofByteArray data)).rawValue? = some v := by
  simp [payload?, and_assoc]

theorem PayloadSnapshot.size_eq {code : Nat} (s : PayloadSnapshot code) :
    s.data.size = (serialType code).width :=
  ((payload?_iff _ _ _).mp s.accepted).2.1

/-- Install locally when a fixed width is needed. The default measure uses the buffer size. -/
@[expose, instance_reducible] def payloadSized (code : Nat) : Blob.Sized (PayloadSnapshot code) :=
  Blob.Sized.ofBytes _ PayloadSnapshot.size_eq

namespace RecordSnapshot

variable (s : RecordSnapshot)

theorem source_eq : s.value.source = File.View.ofByteArray s.data :=
  (parse?_layout s.accepted).1

theorem bytes_eq : Blob.bytes s.value = s.data := by
  change s.value.source.materialize.data = _
  rw [source_eq]
  simp [File.View.materialize, File.View.ofByteArray, File.View.ofBytes, Bytes.length, ByteArray.extract_zero_size]

theorem valEq : Blob.ValEq s.value s := (Blob.valEq_iff_bytes_eq _ _).2 s.bytes_eq

instance : Header.Specific Parsed RecordSnapshot :=
  Header.Specific.ofBlobEq (fun r => congrArg Blob.ofBytes (bytes_eq r).symm)

theorem length_eq : s.value.headerSize +
    (s.value.columns.toList.map fun c => (serialType c.code).width).sum = Blob.byteLength s :=
  (parse?_layout s.accepted).2.1

theorem readBoth_header : Blob.ReadBoth (Blob.segment ⟨0, s.value.headerSize⟩) s s.headerBytes := by
  have h : (Span.mk 0 s.value.headerSize).Fits (Blob.bytes s).size :=
    Nat.le_trans (Nat.le_of_eq (Nat.zero_add _)) (Nat.le.intro s.length_eq)
  rw [Blob.readBoth_segment_iff, Blob.segment?, ite_eq_left h]
  simp only [Span.stop, Nat.zero_add]; rfl

theorem header_read : header? s.headerBytes = some (s.value.columns.toList.map Column.code) :=
  Proofs.Formats.Sqlite.Record.Wire.header_read s.accepted

/-- Reuse the parsed serial codes, keeping the exact header prefix without reparsing. -/
@[expose] def header : HeaderSnapshot :=
  ⟨s.headerBytes, s.value.columns.toList.map Column.code, s.header_read⟩

theorem readBoth_headerSnapshot : Blob.ReadBoth (Blob.segment ⟨0, s.value.headerSize⟩) s s.header :=
  (Blob.readBoth_segment_iff _ _ _).mpr ((Blob.readBoth_segment_iff _ s s.headerBytes).mp s.readBoth_header)

theorem header_size : Blob.byteLength s.header = s.value.headerSize :=
  Blob.segment?_size ((Blob.readBoth_segment_iff _ _ _).mp s.readBoth_headerSnapshot)

variable {i : Nat} {c : Column} (atSlot : s.value.columns.toList[i]? = some c)
include atSlot

theorem column_size : Blob.byteLength c = (serialType c.code).width :=
  ((parse?_layout s.accepted).2.2 i c atSlot).2.2

theorem readBoth_column :
    Blob.ReadBoth (Blob.segment ⟨c.payload.start, (serialType c.code).width⟩) s c := by
  obtain ⟨e, _, w⟩ := (parse?_layout s.accepted).2.2 i c atSlot
  rw [← w, Blob.readBoth_segment_iff, show Blob.bytes s = Blob.bytes c.payload.source from congrArg Bytes.data e.symm]
  exact (Blob.readBoth_segment_iff _ _ _).mp c.readBoth_source

end RecordSnapshot
end Wire
end Silmaril.Formats.Sqlite.Record
