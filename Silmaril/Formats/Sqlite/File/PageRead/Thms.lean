module

public import Silmaril.Formats.Sqlite.File.PageRead.Defs
public import Silmaril.Formats.Sqlite.File.PageLike.Defs
public import Silmaril.Prelude.Pages.Read.Thms
import Silmaril.Formats.Sqlite.File.PageLike.Thms
import Silmaril.Proofs.Formats.Sqlite.File.PageRead

public section
namespace Silmaril.Formats.Sqlite.File

open Silmaril.PageRead
universe u

theorem View.readExact?_eq_mapM {V : Type u} [View.Ops V] (view : V) (off n : Nat) :
    @readExact? V (View.byteSource V) view off n =
      (List.range n).mapM (fun i => View.byte? view (off + i)) := by
  unfold readExact?
  rw [List.range'_eq_map_range, List.mapM_map]
  rfl

theorem View.readExact?_prefix {V : Type u} [View.Ops V] (view : V) (n : Nat) :
    @readExact? V (View.byteSource V) view 0 n = (List.range n).mapM (View.byte? view) := by
  rw [View.readExact?_eq_mapM]
  simp only [Nat.zero_add]

theorem dense_bytes (bs : Bytes) : Dense bs := dense_byteArray bs.data

theorem dense_view (view : View) : Dense view :=
  Silmaril.Proofs.Formats.Sqlite.File.PageRead.dense_view view

theorem View.readExact?_of_sub? (view part : View) (off n : Nat)
    (h : view.sub? off n = some part) :
    readExact? view off n = some part.materialize.toList :=
  Silmaril.Proofs.Formats.Sqlite.File.PageRead.readExact?_of_sub? view part off n h

theorem Image.pageRead_eq (image : Image) (number : Nat) :
    image.pageRead number =
      if number ≤ image.pageCount then Source.pages image.header.pageSize image.source number
      else none :=
  Silmaril.Proofs.Formats.Sqlite.File.PageRead.pageRead_eq image number

theorem image_agrees (image : Image) (size : Nat) :
    Agrees size (Source.pages size image) (ByteSource.byte? image.source) :=
  Silmaril.Proofs.Formats.Sqlite.File.PageRead.image_agrees image size

theorem Image.pageRead_hasCount (image : Image) (hs : 0 < image.header.pageSize)
    (hc : image.pageCount ≤ image.source.length / image.header.pageSize) :
    HasCount image.pageRead image.pageCount :=
  Silmaril.Proofs.Formats.Sqlite.File.PageRead.pageRead_hasCount image hs hc

theorem Image.pageRead_hasCount_of_parse? {source : Bytes} {image : Image}
    (h : Silmaril.Formats.Sqlite.File.parse? source = some image) :
    HasCount image.pageRead image.pageCount :=
  Silmaril.Proofs.Formats.Sqlite.File.PageRead.pageRead_hasCount_of_parse? h

instance : LawfulSource Image where
  agrees image := ⟨ByteSource.byte? image.source, image_agrees image⟩

@[simp] theorem Image.pages_self (image : Image) :
    Source.pages image.header.pageSize image = image.pageRead := ite_eq_left rfl

theorem Image.pages_other (image : Image) {size : Nat} (h : size ≠ image.header.pageSize) :
    Source.pages size image = fun _ => none := ite_eq_right h

theorem Image.pageRead_consistent (image : Image) :
    Consistent image.header.pageSize image.pageRead := by
  rw [← image.pages_self]
  exact consistent image _

/-- The existing packed page and the new projection observe the same full page. -/
theorem Image.pageRead_eq_pageKBytesPage? (image : Image) (hs : image.header.pageSize ≠ 0)
    (number : Nat) :
    image.pageRead number = (image.pageKBytesPage? number).map PageLike.toList := by
  cases h : image.page? number with
  | none => simp [Image.pageRead, Image.pageKBytesPage?, h]
  | some v => simp [Image.pageRead, hs, h, image.pageKBytesPage?_toList number v h]

end Silmaril.Formats.Sqlite.File
