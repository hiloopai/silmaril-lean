module

public import Silmaril.Formats.Sqlite.Snapshot.Defs

/-! Reader agreement and validity for exact SQLite snapshots and their source sets. -/

public section
namespace Silmaril.Formats.Sqlite

variable {α : Type} {reader : ByteArray → Option α} {data : ByteArray}

namespace Snapshot

@[simp] theorem read?_eq_some {s : Snapshot reader} : read? reader data = some s ↔ data = s.data :=
  ⟨fun h => by simp only [read?] at h; split at h <;> cases h; rfl,
   fun h => h ▸ read?_data s⟩

theorem readFrom?_iff {S : Type} [Blob.Image S] [Blob.Bytes S] (a : S) (s : Snapshot reader) :
    readFrom? reader a = some s ↔ Blob.ValEq a s :=
  read?_eq_some.trans (Blob.valEq_iff_bytes_eq a s).symm

@[simp] theorem read?_isSome : (read? reader data).isSome = (reader data).isSome := by
  simp only [read?]
  split <;> simp_all

theorem valid_iff : Valid (Snapshot reader) (Blob.ofBytes data) ↔ (reader data).isSome := by
  rw [← read?_isSome, Option.isSome_iff_exists]
  exact ⟨fun ⟨s, h⟩ => ⟨s, read?_eq_some.mpr (Blob.ofBytes_inj.mp h)⟩,
    fun ⟨s, h⟩ => ⟨⟨s, congrArg Blob.ofBytes (read?_eq_some.mp h)⟩⟩⟩

end Snapshot

namespace Sources

@[simp] theorem mem_iff (s : Sources reader) :
    Blob.IsImage s (Blob.ofBytes data) ↔ reader data = some s.value := by
  change reader (Blob.ofBytes data).out = _ ↔ _
  rw [Blob.out_ofBytes]

theorem valid_iff : Valid (Sources reader) (Blob.ofBytes data) ↔ (reader data).isSome := by
  rw [Option.isSome_iff_exists]
  exact ⟨fun ⟨s, h⟩ => ⟨s.value, (mem_iff s).1 h⟩,
    fun ⟨x, h⟩ => ⟨⟨⟨x⟩, (mem_iff _).2 h⟩⟩⟩

instance : Header.Images (Snapshot reader) (Sources reader) where
  commutes s b :=
    ⟨fun h => ⟨⟨b.out, s.value, h⟩, rfl, (Blob.ofBytes_out b).symm⟩,
     fun ⟨r, e, hb⟩ => (show b = Blob.ofBytes r.data from hb).symm ▸
       (mem_iff s).mpr (r.accepted.trans (congrArg some e))⟩

instance (s : Snapshot reader) : Blob.HasImage s.sources :=
  ⟨⟨Blob.ofBytes s.data, (mem_iff _).mpr s.accepted⟩⟩

variable {S T : Type} [Blob.Image S] [Blob.Bytes S] [Image α T] {t : T} {x : α}

/-- Works on a bounded view, snapshot or any executable source. -/
theorem readBoth_iff (s : S) (h : CanonImage t x) :
    ReadBoth (range reader) s t ↔ reader (Blob.bytes s) = some x := by
  rw [readBoth_iff_at (Blob.Bytes.spec s) h, range, ReadRange.ofPartial_at, Blob.out_ofBytes]

/-- Even if spellings differ, every one decodes to the same observation.
Existence is a separate requirement. -/
theorem readBoth_sources (s : Sources reader) (ht : CanonImage t s.value) (hs : Blob.HasImage s) :
    ReadBoth (range reader) s t :=
  ⟨fun _ h => ⟨_, (ReadRange.ofPartial_at _).mpr h, ht⟩, hs⟩

theorem reads_iff (s : S) (x : α) : Reads reader s x ↔ reader (Blob.bytes s) = some x :=
  letI := Image.ofFn (id : α → α)
  readBoth_iff s (show CanonImage x x from ⟨rfl, id⟩)

theorem reads_iff_image {U : Type} [Blob.Image U] [Blob.Canon U] (s : U) (x : α) :
    Reads reader s x ↔ (image reader).IsImage x (Blob.toBlob s) :=
  letI := Image.ofFn (id : α → α)
  (readBoth_iff_at (Canon.image s) (show CanonImage x x from ⟨rfl, id⟩)).trans
    (ReadRange.ofPartial_at _)

theorem reads_sources (s : Sources reader) (hs : Blob.HasImage s) : Reads reader s s.value :=
  letI := Image.ofFn (id : α → α)
  readBoth_sources s ⟨rfl, id⟩ hs

end Sources
end Silmaril.Formats.Sqlite
