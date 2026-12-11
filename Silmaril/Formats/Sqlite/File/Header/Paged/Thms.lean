module

public import Silmaril.Formats.Sqlite.File.Header.Paged.Defs
import Silmaril.Proofs.Formats.Sqlite.File.Header.Paged.Read

public section
namespace Silmaril.Formats.Sqlite.File.Header

universe u

theorem Raw.readFrom?_iff {α : Type u} [PageRead.ByteSource α] (src : α) (off : Nat) (h : Raw) :
    Raw.readFrom? src off = some h ↔
      ∀ i < 100, PageRead.ByteSource.byte? src (off + i) = h.encode[i]? :=
  Silmaril.Proofs.Formats.Sqlite.File.Header.Paged.readFrom?_iff src off h

theorem Raw.readFrom?_isSome {α : Type u} [PageRead.ByteSource α] (src : α) (off : Nat) :
    (Raw.readFrom? src off).isSome ↔
      ∀ i < 100, (PageRead.ByteSource.byte? src (off + i)).isSome :=
  Silmaril.Proofs.Formats.Sqlite.File.Header.Paged.readFrom?_isSome src off

theorem Raw.read?_eq_readFrom? {V : Type u} [View.Ops V] (v : V) :
    Raw.read? v = if 100 ≤ View.extent v then
      @Raw.readFrom? V (View.byteSource V) v 0 else none :=
  Silmaril.Proofs.Formats.Sqlite.File.Header.Paged.read?_eq_readFrom? v

theorem readPageOne?_iff (size : Nat) (read : PageRead) (h : Header) :
    readPageOne? size read = some h ↔ OnPageOne size read h :=
  Silmaril.Proofs.Formats.Sqlite.File.Header.Paged.readPageOne?_iff size read h

theorem image_counts (image : Image)
    (h : image.header.Counts image.source.length image.pageCount image.physicalPageCount) :
    PageRead.HasCount image.pageRead image.pageCount ∧
    PageRead.HasCount (PageRead.Source.pages image.header.pageSize image.source)
      image.physicalPageCount :=
  Silmaril.Proofs.Formats.Sqlite.File.Header.Paged.image_counts image h

theorem readPageOne?_image {b : Bytes} {image : Image} (parsed : parse? b = some image) :
    readPageOne? image.header.pageSize image.pageRead = some image.header :=
  Silmaril.Proofs.Formats.Sqlite.File.Header.Paged.readPageOne?_image parsed

theorem Raw.read?_project? (b : Bytes) :
    (Raw.read? (View.ofBytes b)).bind Raw.project? = parseHeader? b :=
  Silmaril.Proofs.Formats.Sqlite.File.Header.Paged.read?_project? b

end Silmaril.Formats.Sqlite.File.Header
