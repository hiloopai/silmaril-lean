module

public import Silmaril.Formats.Sqlite.PageTree.Ops
public import Silmaril.Formats.Sqlite.PageTree.Thms
public import Silmaril.Formats.Bytes.Blob.Defs

/-! Physical page-tree bytes, independent of page geometry and logical page count. -/

@[expose] public section
namespace Silmaril.Formats.Sqlite.PageTree

namespace Store

def contents (s : Store) : ByteArray := s.bytes.toByteArray

@[simp] theorem contents_size (s : Store) : s.contents.size = s.logicalLen :=
  (s.bytes.length_toList s.wf).trans s.len_eq

instance : Blob.Image Store := Blob.imageOfBytes contents
instance : Blob.Bytes Store := Blob.Bytes.ofFn contents
instance : Blob.DynSized Store :=
  ⟨logicalLen, Blob.DynSized.ofBytes.inhabitedImage,
   fun h => (Blob.DynSized.ofBytes.size_eq h).trans (contents_size _)⟩

end Store

instance : Blob.Image Image := Blob.imageOfBytes (Store.contents ∘ Image.store)
instance : Blob.Bytes Image := Blob.Bytes.ofFn (Store.contents ∘ Image.store)
instance : Blob.DynSized Image :=
  ⟨fun i => i.store.logicalLen, Blob.DynSized.ofBytes.inhabitedImage,
   fun h => (Blob.DynSized.ofBytes.size_eq h).trans (Store.contents_size _)⟩

namespace StoreView

/-- Slice the tree first, so materializing a page need not flatten the whole database. -/
def contents (v : StoreView) : ByteArray := (v.store.bytes.slice v.start v.length).toByteArray

@[simp] theorem contents_size (v : StoreView) : v.contents.size = v.length :=
  (KBytes.length_toList _ (KBytes.wf_slice _ _ _ v.store.wf (v.store.len_eq.symm ▸ v.bounded))).trans
    (KBytes.len_slice _ _ _)

instance : Blob.Image StoreView := Blob.imageOfBytes contents
instance : Blob.Bytes StoreView := Blob.Bytes.ofFn contents
instance : Blob.DynSized StoreView :=
  ⟨length, Blob.DynSized.ofBytes.inhabitedImage,
   fun h => (Blob.DynSized.ofBytes.size_eq h).trans (contents_size _)⟩

end StoreView

namespace StoragePageView

variable {P : Type} [StoragePage P]

/-- Observe the bounded window via the same getter as `byte?`. No image of `P` is assumed. -/
def contents (v : StoragePageView P) : ByteArray :=
  ⟨Array.ofFn fun i : Fin v.length =>
    StoragePage.getByte v.page ⟨v.start + i.val, by have := v.bounded; omega⟩⟩

@[simp] theorem contents_size (v : StoragePageView P) : v.contents.size = v.length :=
  Array.size_ofFn

instance : Blob.Image (StoragePageView P) := Blob.imageOfBytes contents
instance : Blob.Bytes (StoragePageView P) := Blob.Bytes.ofFn contents
instance : Blob.DynSized (StoragePageView P) :=
  ⟨length, Blob.DynSized.ofBytes.inhabitedImage,
   fun h => (Blob.DynSized.ofBytes.size_eq h).trans (contents_size _)⟩

end StoragePageView
end Silmaril.Formats.Sqlite.PageTree
