module

import Silmaril.Formats.Sqlite.Record.Row.Write
import Silmaril.Formats.Sqlite.Record.Wire.Layout
import Silmaril.Formats.Sqlite.Snapshot.ByteList
import Silmaril.Prelude.Blob.Length.Defs

/-! Consumer checks. A column payload and a SQL BLOB are different interpretations. -/

namespace Silmaril.Formats.Sqlite.Record

open SQLite.Relational (SqlValue)

example : Header.Faithful Wire.RecordSnapshot := inferInstance
example : Blob.Decoder (Snapshot.codec Wire.header?) := inferInstance
example : StructLayout.Representative Parsed := inferInstance
example : StructLayout.Representative Wire.RecordSnapshot := inferInstance
example : HasDynamicLayoutRep Column := inferInstance
example : BytesLike.FromByteList (Row.Result .utf16be) := inferInstance
example : Header.Images (Snapshot (Row.result? .utf8)) (Row.Result .utf8) := inferInstance
example : SQLite.NullableAgrees Value := inferInstance
example : SQLite.BlobLike? Value := inferInstance

example (s : Wire.RecordSnapshot) : Blob.CoeAgreesAt s := inferInstance
example (s : Wire.RecordSnapshot) : (s : KnownBlob).size = s.data.size := rfl
example (s : Wire.RecordSnapshot) : s.header.value = s.value.columns.toList.map Column.code := rfl
example (s : Wire.PayloadSnapshot 5) : Blob.HasLen s 6 :=
  letI := Wire.payloadSized 5
  Blob.hasLen_width s

example (s : Wire.RecordSnapshot) (xs : List SqlValue) :
    letI := Row.resultImage .utf8
    Blob.IsImage xs (s : Blob) ↔ Sources.Reads (Row.result? .utf8) s xs :=
  (Sources.reads_iff_image s xs).symm

example (bytes : Bytes) : Blob.toBlob? (RawValue.blob bytes) = some (Blob.toBlob bytes) := rfl
example (bytes : Bytes) : Blob.NoImage (RawValue.text bytes) := ⟨fun _ h => by cases h⟩
example (t : SQLite.Relational.Text) : Blob.NoImage (SqlValue.text t) := ⟨fun _ h => by cases h⟩
example : True := by
  fail_if_success have : SQLite.Image Column := inferInstance
  fail_if_success have : Blob.Sized Column := inferInstance
  exact True.intro

private def zeroRow : Row.Result .utf8 := ⟨[.integer 0]⟩
private def short : ByteArray := ⟨#[2, 8]⟩
private def long : ByteArray := ⟨#[2, 1, 0]⟩
private theorem hshort : Blob.IsImage zeroRow (Blob.ofBytes short) :=
  (Sources.mem_iff _).2 (by decide +kernel)
private theorem hlong : Blob.IsImage zeroRow (Blob.ofBytes long) :=
  (Sources.mem_iff _).2 (by decide +kernel)

example : ¬ Blob.IsAtom zeroRow := fun h =>
  (by decide +kernel : short ≠ long) (Blob.ofBytes_inj.mp (h.unique hshort hlong))

example : ¬ Nonempty (Blob.DynSized (Row.Result .utf8)) := by
  rintro ⟨d⟩
  have e := (d.size_eq hshort).trans (d.size_eq hlong).symm
  exact (by decide +kernel : short.size ≠ long.size) (by simpa using e)

example : Sources.Reads (Row.result? .utf8) zeroRow [.integer 0] :=
  Sources.reads_sources zeroRow ⟨⟨_, hshort⟩⟩

example : Blob.NoImage (⟨[.text ⟨.utf16be, .empty⟩]⟩ : Row.Result .utf8) :=
  Row.Result.noImage_of_text (t := ⟨.utf16be, .empty⟩) (by simp) (by decide)

example : ¬ Valid Wire.RecordSnapshot (Blob.ofBytes ⟨#[2, 10]⟩) := by
  rw [Snapshot.valid_iff]
  decide +kernel

example : True := by
  fail_if_success have : Blob.Image (List SqlValue) := inferInstance
  fail_if_success have : Blob.Bytes (Row.Result .utf8) := inferInstance
  fail_if_success have : Blob.Sized Wire.RecordSnapshot := inferInstance
  exact True.intro

end Silmaril.Formats.Sqlite.Record
