module

public import Silmaril.Formats.Sqlite.File.Header.Defs
public import Silmaril.Formats.Sqlite.File.Page.Defs

/-! # SQLite database images and page access

The concrete `Image` API is kept compatible: page numbers are SQLite 1-based,
`page?` returns a full storage-page `View`, and `usablePage?` returns the
usable prefix as a `View`.  Page 1 still contains the distinct 100-byte SQLite
file header; b-tree readers must account for that separately from any b-tree
page header.  The generic `Image.Ops` interface factors out the same
operational shape for Memory/File reuse without committing to a separate SQLite
page tree.
-/

@[expose] public section
namespace Silmaril.Formats.Sqlite.File

universe u v

/-- Header page count is authoritative only with its matching change counter;
otherwise SQLite derives the count from physical file size. Trailing complete
pages may exist beyond the authoritative logical page count. -/
structure Image where
  source : Bytes
  header : Header
  pageCount : Nat
  physicalPageCount : Nat

namespace Image

/-- Operational interface for page-addressed database images.

`P` and `V` are `outParam`s so each image instance fixes a single coherent page
implementation and page-view backend.  SQLite page numbers are 1-based. -/
class Ops (I : Type u) (P : outParam (Type v)) (V : outParam (Type v))
    [View.Ops V] [Page.Ops P V] where
  pageSize : I → Nat
  reservedBytes : I → Nat
  pageCount : I → Nat
  page? : I → Nat → Option P

/-- Refinement laws for an image implementation.  `reserved_le_pageSize` is an
explicit geometry boundary; `pageSize - reservedBytes` is meaningful only under
this law or after a checked guard. -/
class LawfulOps (I : Type u) (P : outParam (Type v)) (V : outParam (Type v))
    [View.Ops V] [Page.Ops P V] [Ops I P V] : Prop where
  reserved_le_pageSize (image : I) : Ops.reservedBytes image ≤ Ops.pageSize image
  page?_domain {image : I} {number : Nat} {page : P} :
    Ops.page? image number = some page → 0 < number ∧ number ≤ Ops.pageCount image
  page?_of_domain (image : I) (number : Nat) :
    0 < number → number ≤ Ops.pageCount image → ∃ page, Ops.page? image number = some page
  page?_none_of_oob (image : I) (number : Nat) :
    (number = 0 ∨ Ops.pageCount image < number) → Ops.page? image number = none
  page_size {image : I} {number : Nat} {page : P} :
    Ops.page? image number = some page → Page.size page = Ops.pageSize image

/-- Explicit geometry check for operational code that does not assume
`LawfulOps`. -/
def validGeometry {I : Type u} {P : Type v} {V : Type v}
    [View.Ops V] [Page.Ops P V] [Ops I P V] (image : I) : Prop :=
  Ops.reservedBytes (I := I) (P := P) (V := V) image ≤
    Ops.pageSize (I := I) (P := P) (V := V) image

/-- Full storage-page view for a 1-based page number. -/
def fullView? {I : Type u} {P : Type v} {V : Type v}
    [View.Ops V] [Page.Ops P V] [Ops I P V] (image : I) (number : Nat) : Option V := do
  let page ← Ops.page? (I := I) (P := P) (V := V) image number
  pure (Page.view (P := P) (V := V) page)

/-- Usable prefix of a page as a view.  This is not a smaller physical page:
reserved bytes do not shrink `Page.size`. -/
def usableView? {I : Type u} {P : Type v} {V : Type v}
    [View.Ops V] [Page.Ops P V] [Ops I P V] (image : I) (number : Nat) : Option V := do
  if Ops.reservedBytes (I := I) (P := P) (V := V) image >
      Ops.pageSize (I := I) (P := P) (V := V) image then none else do
    let view ← fullView? (I := I) (P := P) (V := V) image number
    View.subview? view 0 (Ops.pageSize (I := I) (P := P) (V := V) image -
      Ops.reservedBytes (I := I) (P := P) (V := V) image)

end Image

/-- SQLite also recognizes a zero-byte file as an uninitialized empty database.
It has no header, pages, encoding or schema cookie until first initialization. -/
inductive DatabaseFile where
  | empty
  | initialized (image : Image)

def parse? (source : Bytes) : Option Image := do
  let header ← parseHeader? source
  if source.length % header.pageSize != 0 then none else do
    let physicalPageCount := source.length / header.pageSize
    let pageCount := if header.pageCountValid then header.rawPageCount else physicalPageCount
    if pageCount == 0 || pageCount > physicalPageCount || physicalPageCount > 4294967294 ||
        header.reserved > header.pageSize || header.freelistCount > pageCount ||
        header.freelistTrunk > pageCount || header.largestRoot > pageCount then none else
      some ⟨source, header, pageCount, physicalPageCount⟩

def read? (source : Bytes) : Option DatabaseFile :=
  if source.length == 0 then some .empty else DatabaseFile.initialized <$> parse? source

/-- Full storage page by SQLite's 1-based page number. -/
def Image.page? (image : Image) (number : Nat) : Option View :=
  if number == 0 || number > image.pageCount then none else
    (View.ofBytes image.source).sub? ((number-1)*image.header.pageSize) image.header.pageSize

/-- Usable prefix of a page.  The returned view excludes reserved bytes, but the
underlying storage page still has length `header.pageSize`. -/
def Image.usablePage? (image : Image) (number : Nat) : Option View := do
  (← image.page? number).sub? 0 image.header.usableSize

/-- Materialize only an array of shared views, without copying page payloads. -/
def Image.pages? (image : Image) : Option (Array View) :=
  ((List.range image.pageCount).mapM (fun i => image.page? (i+1))).map List.toArray

instance Image.instOpsConcrete : Image.Ops Image View View where
  pageSize := fun image => image.header.pageSize
  reservedBytes := fun image => image.header.reserved
  pageCount := fun image => image.pageCount
  page? := Image.page?

/-- SQLite's pending-byte lock page is never a b-tree, freelist or pointer-map
page, although its position is included in page numbering. -/
def Header.lockPage (header : Header) : Nat := 0x40000000 / header.pageSize + 1

/-- Pointer-map pages are spaced by usable-size/5+1, skipping the pending-byte
page. Page one has no pointer-map entry. -/
def pointerMapPage (header : Header) (page : Nat) : Nat :=
  if page < 2 then 0 else
    let stride := header.usableSize / 5 + 1
    let candidate := (page-2)/stride*stride+2
    if candidate == header.lockPage then candidate+1 else candidate

def Header.isPointerMapPage (header : Header) (page : Nat) : Bool :=
  header.autoVacuum && page ≥ 2 && pointerMapPage header page == page

inductive PageRole where
  | btree | overflow | freelistTrunk | freelistLeaf | pointerMap | lockByte
  deriving DecidableEq, Repr

structure FreelistTrunk where
  next : Nat
  leaves : Array Nat
  deriving DecidableEq, Repr

def parseFreelistTrunk? (image : Image) (number : Nat) : Option FreelistTrunk := do
  if number < 2 || number == image.header.lockPage || image.header.isPointerMapPage number then none else do
  let page ← image.usablePage? number
  let next ← page.be? 0 4
  let count ← page.be? 4 4
  if next > image.pageCount || count > page.length/4-2 then none else do
    let leaves ← (List.range count).mapM (fun i => page.be? (8+4*i) 4)
    if leaves.any (fun p => p < 2 || p > image.pageCount || p == number || p == image.header.lockPage || image.header.isPointerMapPage p)
      then none else some ⟨next, leaves.toArray⟩

structure Freelist where
  trunks : List Nat
  leaves : List Nat
  deriving DecidableEq, Repr

def freelistAux? (image : Image) : Nat → Nat → List Nat → List Nat → Option Freelist
  | _, 0, trunks, leaves => some ⟨trunks.reverse, leaves.reverse⟩
  | 0, _+1, _, _ => none
  | fuel+1, number, trunks, leaves => do
    if (trunks ++ leaves).contains number then none else do
      let trunk ← parseFreelistTrunk? image number
      let newLeaves := trunk.leaves.toList
      if !decide (newLeaves ++ number :: trunks ++ leaves).Nodup then none else
        freelistAux? image fuel trunk.next (number :: trunks) (newLeaves.reverse ++ leaves)

def freelist? (image : Image) : Option Freelist := do
  let result ← freelistAux? image image.pageCount image.header.freelistTrunk [] []
  if result.trunks.length + result.leaves.length == image.header.freelistCount then some result else none

inductive PointerKind where
  | root | free | firstOverflow | nextOverflow | btreeChild
  deriving DecidableEq, Repr

def PointerKind.ofNat? : Nat → Option PointerKind
  | 1 => some .root | 2 => some .free | 3 => some .firstOverflow
  | 4 => some .nextOverflow | 5 => some .btreeChild | _ => none

structure PointerEntry where
  kind : PointerKind
  parent : Nat
  deriving DecidableEq, Repr

def pointerEntry? (image : Image) (page : Nat) : Option PointerEntry := do
  if !image.header.autoVacuum || page < 3 || page > image.pageCount || page == image.header.lockPage
    then none else do
      let mapPage := pointerMapPage image.header page
      if page ≤ mapPage then none else do
        let view ← image.usablePage? mapPage
        let offset := (page-mapPage-1)*5
        let kind ← PointerKind.ofNat? (← view.be? offset 1)
        let parent ← view.be? (offset+1) 4
        if parent > image.pageCount then none else
          match kind with
          | .root | .free => if parent == 0 then some ⟨kind,parent⟩ else none
          | _ => if parent == 0 then none else some ⟨kind,parent⟩

end Silmaril.Formats.Sqlite.File
