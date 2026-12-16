module

public import Silmaril.Formats.Sqlite.File.Image.Blob.Defs
public import Silmaril.Formats.Sqlite.File.Header.Blob.Thms
public import Silmaril.Prelude.Blob.Codec.Thms
public import Silmaril.Prelude.Framing.Defs
import Silmaril.Proofs.Formats.Sqlite.File.Image.Blob.Reads

/-! Source identity and exact reads of detached SQLite bytes. -/

public section
namespace Silmaril.Formats.Sqlite
namespace WireBytes

variable {α : Type} {n : Nat} {read : ByteArray → Option α}

@[simp] theorem decode?_encode (x : WireBytes n read) :
    decode? n read x.encode = some x := by
  rw [encode, decode?, dite_eq_left x.size_eq, Option.pbind_eq_some_iff]
  exact ⟨x.value, x.decoded, rfl⟩

instance : Blob.Decoder (codec n read) := ⟨decode? n read, decode?_encode⟩

instance : Silmaril.Header.Faithful (WireBytes n read) :=
  ⟨fun h => Blob.Decoder.encode_injective (codec := codec n read) (Blob.ofBytes_inj.mp h)⟩

theorem valid_iff (b : ByteArray) :
    Silmaril.Valid (WireBytes n read) (Blob.ofBytes b) ↔ b.size = n ∧ (read b).isSome := by
  rw [Option.isSome_iff_exists]
  exact ⟨fun ⟨⟨s, e⟩⟩ => (Blob.ofBytes_inj.mp e) ▸ ⟨s.size_eq, _, s.decoded⟩,
    fun ⟨len, v, h⟩ => ⟨⟨⟨⟨b, len⟩, v, h⟩, rfl⟩⟩⟩

@[simp] theorem decode?_eq_some {b : ByteArray} {x : WireBytes n read} :
    decode? n read b = some x ↔ b = x.encode := by
  refine ⟨?_, fun h => h ▸ decode?_encode x⟩
  unfold decode?; split <;> simp [Option.pbind_eq_some_iff]
  rintro v hv rfl; rfl

theorem readAt?_iff {S : Type _} [Blob.Image S] [Blob.Bytes S] (s : S) (i : Nat)
    (x : WireBytes n read) :
    readAt? n read s i = some x ↔ Blob.ReadBoth (Blob.segment ⟨i, n⟩) s x := by
  rw [Blob.readBoth_segment_iff]
  simp only [readAt?, Option.bind_eq_some_iff, decode?_eq_some, exists_eq_right]
  rfl

end WireBytes

theorem File.View.readBoth_sliceBytes (v : File.View) (s : Span) (h : s.Fits v.length) :
    Blob.ReadBoth (Blob.segment s) v (v.sliceBytes s h) :=
  Proofs.Formats.Sqlite.File.Image.Blob.slice v s h

namespace File.Image

theorem page?_readBoth {i : Image} {n : Nat} {p : View} (h : i.page? n = some p) :
    Blob.ReadBoth (Blob.segment ⟨(n - 1) * i.header.pageSize, i.header.pageSize⟩) i p := by
  obtain ⟨_, _, source, start, len⟩ := page?_spec _ _ _ h
  rw [Blob.readBoth_segment_iff, ← start, ← len,
    show Blob.bytes i = Blob.bytes p.source from congrArg Bytes.data source.symm]
  exact (Blob.readBoth_segment_iff _ _ _).mp p.readBoth_source

theorem pageBytes?_readBoth {i : Image} {n : Nat} {p : Blob.FixedBytes i.header.pageSize}
    (h : i.pageBytes? n = some p) :
    Blob.ReadBoth (Blob.segment ⟨(n - 1) * i.header.pageSize, i.header.pageSize⟩) i p := by
  obtain ⟨v, e, hv⟩ := Option.pbind_eq_some_iff.mp h
  cases Option.some.inj hv
  exact (Blob.readBoth_segment_iff _ i _).mpr ((Blob.readBoth_segment_iff _ i v).mp (page?_readBoth e))

namespace Checked

theorem physical_size (x : Checked) :
    Blob.byteLength x = x.image.physicalPageCount * x.image.header.pageSize :=
  ((parse?_counts_iff _ _).mp x.parsed).2.2.2.1

theorem header (x : Checked) :
    ∃ h : Header.Raw.Validated, Blob.SQLiteHeader x h ∧ h.header = x.image.header :=
  (Blob.SQLiteHeader.parseHeader?_iff _ _).mp ((parse?_counts_iff _ _).mp x.parsed).2.1

@[simp] theorem decode?_encode (x : Checked) : decode? x.encode = some x :=
  Option.pbind_eq_some_iff.mpr ⟨x.image, x.parsed, rfl⟩

instance : Blob.Decoder codec := ⟨decode?, decode?_encode⟩

instance : Silmaril.Header.Faithful Checked :=
  ⟨fun h => Blob.Decoder.encode_injective (codec := codec) (Blob.ofBytes_inj.mp h)⟩

theorem decode?_iff (b : ByteArray) (x : Checked) :
    decode? b = some x ↔ parse? ⟨b⟩ = some x.image := by
  rw [decode?, Option.pbind_eq_some_iff]
  exact ⟨fun ⟨_, h, e⟩ => (Option.some.inj e) ▸ h, fun h => ⟨x.image, h, rfl⟩⟩

theorem valid_iff (b : ByteArray) :
    Silmaril.Valid Checked (Blob.ofBytes b) ↔ (parse? ⟨b⟩).isSome := by
  rw [Option.isSome_iff_exists]
  exact ⟨fun ⟨⟨x, e⟩⟩ => (Blob.ofBytes_inj.mp e) ▸ ⟨_, x.parsed⟩, fun ⟨i, hi⟩ =>
    let h := ((parse?_counts_iff _ _).mp hi).1
    ⟨⟨⟨i, h ▸ hi⟩, congrArg (Blob.ofBytes ∘ Bytes.data) h⟩⟩⟩

end Checked
end File.Image
end Silmaril.Formats.Sqlite
