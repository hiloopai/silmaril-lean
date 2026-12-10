module

import Silmaril.Formats.Sqlite.PageTree.Ops
import Silmaril.Prelude.Sector.ChunkPage.Thms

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

-- Generic header parsing over canonical 512-byte `PageTree.Store` chunks.
example : (_root_.Silmaril.Formats.Sqlite.File.Header.read? store4096View).map (·.pageSize) = some 4096 := by decide +kernel

-- Generic header parsing over the existing 4 KiB `ChunkPage` representation.
example : (_root_.Silmaril.Formats.Sqlite.File.Header.read? chunk4096View).map (·.pageSize) = some 4096 := by decide +kernel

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

-- Lookup links to the concrete SQLite view at header and tail offsets.
example : _root_.Silmaril.Formats.Sqlite.File.View.byte? store4096View 16 =
    _root_.Silmaril.Formats.Sqlite.File.View.byte? concrete4096View 16 := by decide +kernel
example : _root_.Silmaril.Formats.Sqlite.File.View.byte? store4096View 4095 =
    _root_.Silmaril.Formats.Sqlite.File.View.byte? concrete4096View 4095 := by decide +kernel
example : _root_.Silmaril.Formats.Sqlite.File.View.byte? chunk4096View 16 =
    _root_.Silmaril.Formats.Sqlite.File.View.byte? concrete4096View 16 := by decide +kernel
example : _root_.Silmaril.Formats.Sqlite.File.View.byte? chunk4096View 4095 =
    _root_.Silmaril.Formats.Sqlite.File.View.byte? concrete4096View 4095 := by decide +kernel

end Silmaril.Formats.Sqlite.PageTree
