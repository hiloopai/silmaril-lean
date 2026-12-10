module

import Silmaril.Formats.Sqlite.PageTree.Ops
import Silmaril.Formats.Sqlite.PageTree.ChunkPage

/-! # Kernel checks for generic SQLite view adapters

The checks use one actual 4096-byte SQLite database page and compare three
bounded, non-materializing views of the same bytes:

* concrete `File.View` over `Bytes`,
* `PageTree.StoreView` over canonical 512-byte `PageTree.Store` chunks,
* `StoragePageView ChunkPage` over the existing 4 KiB/four-chunk/eight-sector page type.
-/

set_option maxRecDepth 4096
set_option maxHeartbeats 900000

namespace Silmaril.Formats.Sqlite.PageTree

open Silmaril Silmaril.Formats

private def header4096 : List UInt8 := [
  83, 81, 76, 105, 116, 101, 32, 102, 111, 114, 109, 97, 116, 32, 51, 0,
  16, 0, 1, 1, 0, 64, 32, 32,
  0, 0, 0, 1,  0, 0, 0, 1,
  0, 0, 0, 0,  0, 0, 0, 0,
  0, 0, 0, 0,  0, 0, 0, 1,
  0, 0, 0, 0,  0, 0, 0, 0,
  0, 0, 0, 1,  0, 0, 0, 0,
  0, 0, 0, 0,  0, 0, 0, 0,
  0, 0, 0, 0,  0, 0, 0, 0,  0, 0, 0, 0,  0, 0, 0, 0,  0, 0, 0, 0,
  0, 0, 0, 1,  0, 0, 0, 0
]

private def sqlite4096List : List UInt8 := header4096 ++ List.replicate (4096 - 100) 0

private def sqlite4096Bytes : Bytes :=
  let hdr : ByteArray := header4096.toByteArray
  ⟨hdr ++ ByteArray.mk ((List.replicate (4096 - 100) (0 : UInt8)).toArray)⟩

private def concrete4096View : _root_.Silmaril.Formats.Sqlite.File.View :=
  _root_.Silmaril.Formats.Sqlite.File.View.ofBytes sqlite4096Bytes

private def store4096 : Store := Store.ofList sqlite4096List

private def store4096View : StoreView := StoreView.ofStore store4096

private def image4096 : Image :=
  { cfg := { pageExp := 3, pageExp_le := by decide, reserved := 0, reserved_le := by decide }
    store := store4096
    logicalPageCount := 1 }

private def firstSector4096 : Sector :=
  Sector.ofNatWrap (KBytes.leVal (header4096 ++ List.replicate (512 - 100) 0))

private def chunk4096 : ChunkPage :=
  { c0 := { first := firstSector4096, second := Sector.zero }
    c1 := Blake3Page.zero
    c2 := Blake3Page.zero
    c3 := Blake3Page.zero }

private def chunk4096View : StoragePageView ChunkPage := StoragePageView.ofPage chunk4096

-- The page fixture is one full 4096-byte database page.
example : sqlite4096List.length = 4096 := by decide +kernel

-- Generic header parsing over the concrete byte view.
example : (_root_.Silmaril.Formats.Sqlite.File.Header.read? concrete4096View).map (·.pageSize) = some 4096 := by decide +kernel
example : (_root_.Silmaril.Formats.Sqlite.File.Header.read? concrete4096View).map (·.reserved) = some 0 := by decide +kernel

-- Generic header parsing over canonical 512-byte `PageTree.Store` chunks.
example : (_root_.Silmaril.Formats.Sqlite.File.Header.read? store4096View).map (·.pageSize) = some 4096 := by decide +kernel
example : (_root_.Silmaril.Formats.Sqlite.File.Header.read? store4096View).map (·.reserved) = some 0 := by decide +kernel

-- Generic header parsing over the existing 4 KiB `ChunkPage` representation.
example : (_root_.Silmaril.Formats.Sqlite.File.Header.read? chunk4096View).map (·.pageSize) = some 4096 := by decide +kernel
example : (_root_.Silmaril.Formats.Sqlite.File.Header.read? chunk4096View).map (·.reserved) = some 0 := by decide +kernel

-- The bounded backend views give the same header observation on the same 4096-byte input.
example : _root_.Silmaril.Formats.Sqlite.File.Header.read? store4096View =
    _root_.Silmaril.Formats.Sqlite.File.Header.read? concrete4096View := by decide +kernel
example : _root_.Silmaril.Formats.Sqlite.File.Header.read? chunk4096View =
    _root_.Silmaril.Formats.Sqlite.File.Header.read? concrete4096View := by decide +kernel

-- `StoreView.sub?` is a same-backend bounded view, and the generic image adapter returns it.
example : (StoreView.sub? store4096View 0 100).map _root_.Silmaril.Formats.Sqlite.File.View.extent = some 100 := by decide +kernel

example : ((_root_.Silmaril.Formats.Sqlite.File.Image.fullView? (I := Image) (P := StoreView)
    (V := StoreView) image4096 1).bind _root_.Silmaril.Formats.Sqlite.File.Header.read?).map
    (·.pageSize) = some 4096 := by decide +kernel

example : ((_root_.Silmaril.Formats.Sqlite.File.Image.fullView? (I := Image) (P := StoreView)
    (V := StoreView) image4096 1).bind _root_.Silmaril.Formats.Sqlite.File.Header.read?).map
    (·.reserved) = some 0 := by decide +kernel

-- Lookup links to the concrete SQLite view at header and tail offsets.
example : _root_.Silmaril.Formats.Sqlite.File.View.byte? store4096View 16 =
    _root_.Silmaril.Formats.Sqlite.File.View.byte? concrete4096View 16 := by decide +kernel
example : _root_.Silmaril.Formats.Sqlite.File.View.byte? store4096View 4095 =
    _root_.Silmaril.Formats.Sqlite.File.View.byte? concrete4096View 4095 := by decide +kernel
example : _root_.Silmaril.Formats.Sqlite.File.View.byte? chunk4096View 16 =
    _root_.Silmaril.Formats.Sqlite.File.View.byte? concrete4096View 16 := by decide +kernel
example : _root_.Silmaril.Formats.Sqlite.File.View.byte? chunk4096View 4095 =
    _root_.Silmaril.Formats.Sqlite.File.View.byte? concrete4096View 4095 := by decide +kernel

/-! ## Real 4 KiB page checks against eight 512-byte chunks -/

private def sectorWithByte (offset byte : Nat) : Sector :=
  Sector.ofNatWrap (byte * 256 ^ offset)

private def fourKPageA : ChunkPage :=
  { c0 := { first := sectorWithByte 511 170, second := sectorWithByte 0 187 }
    c1 := Blake3Page.zero
    c2 := Blake3Page.zero
    c3 := { first := Sector.zero, second := sectorWithByte 511 204 } }

private def fourKPageB : ChunkPage :=
  { c0 := { first := sectorWithByte 511 17, second := sectorWithByte 0 34 }
    c1 := Blake3Page.zero
    c2 := Blake3Page.zero
    c3 := { first := Sector.zero, second := sectorWithByte 511 51 } }

private def fourKPageAStore : Store := Store.ofChunkPage fourKPageA
private def fourKPageAStoreView : StoreView := StoreView.ofStore fourKPageAStore
private def fourKPageAView : StoragePageView ChunkPage := StoragePageView.ofPage fourKPageA

private def twoFourKPagesStore : Store :=
  let tree := KBytes.ofChunks chunkSize 8192 [
    fourKPageA.c0.first.val, fourKPageA.c0.second.val,
    fourKPageA.c1.first.val, fourKPageA.c1.second.val,
    fourKPageA.c2.first.val, fourKPageA.c2.second.val,
    fourKPageA.c3.first.val, fourKPageA.c3.second.val,
    fourKPageB.c0.first.val, fourKPageB.c0.second.val,
    fourKPageB.c1.first.val, fourKPageB.c1.second.val,
    fourKPageB.c2.first.val, fourKPageB.c2.second.val,
    fourKPageB.c3.first.val, fourKPageB.c3.second.val]
  have hlen : tree.len = 8192 := by
    simp [tree, chunkSize, KBytes.ofChunks, KBytes.ofChunksAux, KBytes.chain, KBytes.leftLeaves,
      KBytes.len]
  ⟨tree, KBytes.wf_ofChunks chunkSize 8192 _, 8192, hlen⟩

private def twoFourKPagesImage : Image :=
  { cfg := { pageExp := 3, pageExp_le := by decide, reserved := 0, reserved_le := by decide }
    store := twoFourKPagesStore
    logicalPageCount := 2 }

private def fourKPageBView : StoragePageView ChunkPage := StoragePageView.ofPage fourKPageB

-- Single real 4 KiB page: cross-sector bytes 511/512 agree between existing `ChunkPage`
-- backing and the eight canonical 512-byte `KBytes` chunks.
example : _root_.Silmaril.Formats.Sqlite.File.View.byte? fourKPageAView 511 =
    _root_.Silmaril.Formats.Sqlite.File.View.byte? fourKPageAStoreView 511 := by decide +kernel
example : _root_.Silmaril.Formats.Sqlite.File.View.byte? fourKPageAView 512 =
    _root_.Silmaril.Formats.Sqlite.File.View.byte? fourKPageAStoreView 512 := by decide +kernel
example : _root_.Silmaril.Formats.Sqlite.File.View.readBE? fourKPageAView 511 2 =
    _root_.Silmaril.Formats.Sqlite.File.View.readBE? fourKPageAStoreView 511 2 := by decide +kernel
example : _root_.Silmaril.Formats.Sqlite.File.View.readLE? fourKPageAView 511 2 =
    _root_.Silmaril.Formats.Sqlite.File.View.readLE? fourKPageAStoreView 511 2 := by decide +kernel

-- The actual values at the sector boundary: BE = 0xAABB, LE = 0xBBAA.
example : _root_.Silmaril.Formats.Sqlite.File.View.readBE? fourKPageAStoreView 511 2 =
    some 43707 := by decide +kernel
example : _root_.Silmaril.Formats.Sqlite.File.View.readLE? fourKPageAStoreView 511 2 =
    some 48042 := by decide +kernel

-- Single real 4 KiB page: a late byte in sector 7 is still the same observation.
example : _root_.Silmaril.Formats.Sqlite.File.View.byte? fourKPageAView 4095 =
    _root_.Silmaril.Formats.Sqlite.File.View.byte? fourKPageAStoreView 4095 := by decide +kernel
example : _root_.Silmaril.Formats.Sqlite.File.View.byte? fourKPageAStoreView 4095 = some 204 := by
  decide +kernel

-- The generic theorem gives the non-fixture correspondence for any `ChunkPage` byte.
example (i : Fin 4096) : (Store.ofChunkPage fourKPageA).byte? i.val = some (fourKPageA.getByte i) :=
  Store.byte?_ofChunkPage fourKPageA i

-- Two real 4 KiB pages in one 8192-byte store: page 2 has its own cross-sector and late-sector
-- observations, again agreeing with the existing 4096-byte page representation.
example : twoFourKPagesImage.physicalPageCount = 2 := by rfl
example : twoFourKPagesImage.pageByte? 2 511 =
    _root_.Silmaril.Formats.Sqlite.File.View.byte? fourKPageBView 511 := by decide +kernel
example : twoFourKPagesImage.pageByte? 2 512 =
    _root_.Silmaril.Formats.Sqlite.File.View.byte? fourKPageBView 512 := by decide +kernel
example : twoFourKPagesImage.pageByte? 2 4095 =
    _root_.Silmaril.Formats.Sqlite.File.View.byte? fourKPageBView 4095 := by decide +kernel

example : twoFourKPagesImage.pageReadBE? 2 511 2 = some 4386 := by decide +kernel
example : twoFourKPagesImage.pageReadLE? 2 511 2 = some 8721 := by decide +kernel
example : twoFourKPagesImage.pageByte? 2 4095 = some 51 := by decide +kernel

end Silmaril.Formats.Sqlite.PageTree
