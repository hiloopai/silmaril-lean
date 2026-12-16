module

public import Silmaril.Formats.Sqlite.BTree.Rowid.Write.Blob.Defs

/-! Exact length and roundtrip given the external page number. -/

public section
namespace Silmaril.Formats.Sqlite.BTree.Rowid.Write.Page

@[simp] theorem bytes_ofBytes (n : Nat) (b : ByteArray) : Blob.bytes (ofBytes n b) = b := rfl

@[simp] theorem ofBytes_bytes (p : Page) : ofBytes p.number (Blob.bytes p) = p := rfl

@[simp] theorem byteLength (p : Page) : Blob.byteLength p = p.bytes.length := rfl

theorem valEq_iff (p q : Page) : Blob.ValEq p q ↔ p.bytes = q.bytes :=
  (Blob.valEq_iff_bytes_eq p q).trans
    ⟨congrArg (fun b : ByteArray => b.data.toList), congrArg (fun xs : List UInt8 => ByteArray.mk xs.toArray)⟩

theorem readBoth_view (p : Page) : Blob.ReadBoth (Blob.segment ⟨0, p.bytes.length⟩) p p.view :=
  (Blob.readBoth_segment_iff _ p _).2 ((Blob.readBoth_segment_iff _ p.view.source _).1 p.view.readBoth_source)

end Silmaril.Formats.Sqlite.BTree.Rowid.Write.Page
