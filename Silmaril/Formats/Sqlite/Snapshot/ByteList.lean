module

public import Silmaril.Formats.Sqlite.Snapshot.Thms
public import Silmaril.Prelude.Bytes.Like

/-! Optional byte-list interface to the same readers, with no second codec. -/

@[expose] public section
namespace Silmaril.Formats.Sqlite

variable {α : Type} {reader : ByteArray → Option α}

namespace Snapshot

instance : BytesLike (Snapshot reader) := ⟨fun s bs => bs.toByteArray = s.data⟩
instance : BytesLike.Functional (Snapshot reader) where
  functional _ _ _ h k := by
    simpa using congrArg (fun b : ByteArray => b.data.toList) (h.trans k.symm)
instance : BytesLike.Injective (Snapshot reader) :=
  ⟨fun _ _ _ h k => data_injective (h.symm.trans k)⟩
instance : BytesLike.BytesToList (Snapshot reader) where
  toByteList s := s.data.data.toList
  sound _ := ByteArray.ext (Array.toList_inj.mp List.toList_data_toByteArray)
instance : BytesLike.FromByteList (Snapshot reader) where
  fromByteList bs := read? reader bs.toByteArray
  sound _ _ h := read?_eq_some.mp h
  complete s _ h := ⟨s, read?_eq_some.mpr h, h⟩

theorem denote_iff (s : Snapshot reader) (bs : List UInt8) :
    BytesLike.denote s bs ↔ Blob.IsImage s (Blob.ofBytes bs.toByteArray) :=
  Blob.ofBytes_inj.symm

end Snapshot

namespace Sources

instance : BytesLike (Sources reader) := ⟨fun s bs => reader bs.toByteArray = some s.value⟩
instance : BytesLike.Injective (Sources reader) :=
  ⟨fun _ _ _ h k => congrArg mk (Option.some.inj (h.symm.trans k))⟩
instance : BytesLike.FromByteList (Sources reader) where
  fromByteList bs := (reader bs.toByteArray).map mk
  sound _ _ h := by obtain ⟨x, e, rfl⟩ := Option.map_eq_some_iff.mp h; exact e
  complete s _ h := ⟨s, Option.map_eq_some_iff.mpr ⟨s.value, h, rfl⟩, h⟩

theorem denote_iff (s : Sources reader) (bs : List UInt8) :
    BytesLike.denote s bs ↔ Blob.IsImage s (Blob.ofBytes bs.toByteArray) :=
  (mem_iff s).symm

end Sources
end Silmaril.Formats.Sqlite
