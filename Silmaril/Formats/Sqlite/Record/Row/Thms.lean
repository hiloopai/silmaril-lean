module

public import Silmaril.Formats.Sqlite.Record.Row.Defs
public import Silmaril.Formats.Sqlite.Record.Wire.Thms
public import Silmaril.Formats.Sqlite.Record.Raw.Projection.Thms
public import Silmaril.Prelude.SQLite.Views.Thms

/-! Agreement between storage-class projections and the existing record reader. -/

public section
namespace Silmaril.Formats.Sqlite.Record

theorem RawValue.toResult_blob? (enc : SQLite.Relational.TextEncoding) (v : RawValue) :
    Blob.toBlob? (v.toResult enc) = Blob.toBlob? v := by
  change Row.storedBlob? (v.toResult enc) = v.blob?
  cases v <;> try rfl
  simp only [toResult, SQLite.Relational.SqlValue.ofRealBits]; split <;> rfl

theorem RawValue.result_text {enc : SQLite.Relational.TextEncoding} {v : RawValue}
    {t : SQLite.Relational.Text} (h : v.toResult enc = .text t) : t.encoding = enc := by
  cases v <;> simp only [toResult, SQLite.Relational.SqlValue.ofRealBits] at h
  all_goals (try split at h) <;> cases h
  rfl

namespace Row

variable (enc : File.TextEncoding) (s : Wire.RecordSnapshot)

theorem decoded?_eq_raw (data : ByteArray) :
    decoded? enc data = (raw? data).bind fun xs =>
      (xs.toList.mapM (RawValue.toValue? enc)).map List.toArray :=
  (decodeRaw?_projection enc ⟨data⟩).symm

theorem raw?_data : raw? s.data = s.value.rawValues? := by
  change (Wire.record? s.data).bind _ = _
  rw [s.accepted]; rfl

theorem decoded?_data : decoded? enc s.data = s.value.values? enc := by
  change (Wire.record? s.data).bind _ = _
  rw [s.accepted]; rfl

theorem reads_values (xs : List Value) :
    Sources.Reads (values? enc) s xs ↔ (s.value.values? enc).map Array.toList = some xs := by
  rw [Sources.reads_iff, show Blob.bytes s = s.data from rfl, values?, decoded?_data]

theorem reads_result (encoding : SQLite.Relational.TextEncoding) (xs : List SQLite.Relational.SqlValue) :
    Sources.Reads (result? encoding) s xs ↔
      (s.value.rawValues?.map fun vs => vs.toList.map (RawValue.toResult encoding)) = some xs := by
  rw [Sources.reads_iff, show Blob.bytes s = s.data from rfl, result?, raw?_data]

/-- All TEXT entries in one result spelling use the selected encoding. -/
theorem Result.text_encoding {e : SQLite.Relational.TextEncoding} {r : Result e} {b : Blob}
    {t : SQLite.Relational.Text} (h : Blob.IsImage r b) (mem : .text t ∈ r.value) : t.encoding = e := by
  obtain ⟨xs, _, eq⟩ := Option.map_eq_some_iff.mp (show result? e b.out = some r.value from h)
  obtain ⟨_, _, hv⟩ := List.mem_map.mp (eq.symm ▸ mem)
  exact RawValue.result_text hv

theorem Result.noImage_of_text {e : SQLite.Relational.TextEncoding} {r : Result e}
    {t : SQLite.Relational.Text} (mem : .text t ∈ r.value) (ne : t.encoding ≠ e) : Blob.NoImage r :=
  ⟨fun _ h => ne (text_encoding h mem)⟩

end Row
end Silmaril.Formats.Sqlite.Record
