module

public import Silmaril.Formats.Sqlite.File.Image.Blob.Thms
public import Silmaril.Formats.Sqlite.Snapshot.Thms
public import Silmaril.Prelude.LayoutRep.Defs

/-! Change between a width-indexed wire image and a SQLite reader snapshot
without copying the source or running the reader again. -/

@[expose] public section
namespace Silmaril.Formats.Sqlite.WireBytes

variable {α : Type} {n : Nat} {read : ByteArray → Option α}

def toSnapshot (x : WireBytes n read) : Snapshot read :=
  ⟨x.data, x.value, x.decoded⟩

def ofSnapshot (s : Snapshot read) (size : s.data.size = n) : WireBytes n read :=
  ⟨⟨s.data, size⟩, s.value, s.accepted⟩

@[instance_reducible] def snapshotIso (n : Nat) (read : ByteArray → Option α) :
    LayoutIso (WireBytes n read) {s : Snapshot read // s.data.size = n} where
  toFun x := ⟨x.toSnapshot, x.size_eq⟩
  invFun s := ofSnapshot s.val s.property
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] theorem bytes_toSnapshot (x : WireBytes n read) :
    Blob.bytes x.toSnapshot = Blob.bytes x := rfl

@[simp] theorem value_toSnapshot (x : WireBytes n read) :
    x.toSnapshot.value = x.value := rfl

theorem snapshot_read_iff (x : WireBytes n read) (b : ByteArray) :
    Snapshot.read? read b = some x.toSnapshot ↔ decode? n read b = some x := by
  rw [Snapshot.read?_eq_some, decode?_eq_some]; rfl

theorem sources_image (x : WireBytes n read) :
    Blob.IsImage x.toSnapshot.sources (Blob.toBlob x) :=
  (Sources.mem_iff _).mpr x.decoded

end Silmaril.Formats.Sqlite.WireBytes
