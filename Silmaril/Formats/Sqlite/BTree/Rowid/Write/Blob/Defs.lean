module

public import Silmaril.Formats.Sqlite.BTree.Rowid.Write.Defs
public import Silmaril.Formats.Sqlite.File.View.Blob.Defs

/-! The rowid writer's exact page body. Its destination page number is external. -/

@[expose] public section
namespace Silmaril.Formats.Sqlite.BTree.Rowid.Write.Page

def contents (p : Page) : ByteArray := ⟨p.bytes.toArray⟩

instance : Blob.Image Page := Blob.imageOfBytes contents
instance : Blob.Bytes Page := Blob.Bytes.ofFn contents
instance : Blob.DynSized Page :=
  ⟨fun p => p.bytes.length, Blob.DynSized.ofBytes.inhabitedImage, Blob.DynSized.ofBytes.size_eq⟩

/-- Attach an address without validating a page size or interpreting any header. -/
def ofBytes (number : Nat) (data : ByteArray) : Page := ⟨number, data.data.toList⟩

def view (p : Page) : File.View := .ofByteArray p.contents

end Silmaril.Formats.Sqlite.BTree.Rowid.Write.Page
