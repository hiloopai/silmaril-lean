module

public import Silmaril.Formats.Sqlite.PageTree.Header.Thms

/-!
# Checks for SQLite header reads over page-tree stores

These are executable kernel checks for the backend-side `TreeView` adapter.  They exercise a
single 4 KiB SQLite page header through the generic `File.Header.read?` reader and compare the
same bytes against the existing `ChunkPage` 4096-byte storage representation.
-/

set_option maxRecDepth 20000

@[expose] public section

namespace Silmaril.Formats.Sqlite.PageTree.Header.Checks

open Silmaril.Formats
open Silmaril.Formats.Sqlite.PageTree

/-- One 4096-byte SQLite header page with a minimal valid database header. -/
def sqlite4096HeaderByte : Nat → UInt8
  | 0 => 83   -- S
  | 1 => 81   -- Q
  | 2 => 76   -- L
  | 3 => 105  -- i
  | 4 => 116  -- t
  | 5 => 101  -- e
  | 6 => 32
  | 7 => 102  -- f
  | 8 => 111  -- o
  | 9 => 114  -- r
  | 10 => 109 -- m
  | 11 => 97  -- a
  | 12 => 116 -- t
  | 13 => 32
  | 14 => 51  -- 3
  | 15 => 0
  | 16 => 16  -- page size high byte: 0x1000 = 4096, big-endian
  | 17 => 0
  | 18 => 1   -- write version
  | 19 => 1   -- read version
  | 20 => 0   -- reserved bytes
  | 21 => 64
  | 22 => 32
  | 23 => 32
  | 96 => 3
  | 97 => 46
  | 98 => 0
  | 99 => 0
  | _ => 0

def sqlite4096Bytes : List UInt8 := (List.range 4096).map sqlite4096HeaderByte

def sqlite4096Store : Store := Store.ofList sqlite4096Bytes

def sqlite4096View : TreeView := TreeView.full sqlite4096Store

/-- The generic header reader sees the 4 KiB page size through the page-tree view. -/
theorem sqlite4096_header_pageSize :
    (File.Header.read? sqlite4096View).map (·.pageSize) = some 4096 := by
  rfl

/-- The generic header reader sees no reserved tail through the page-tree view. -/
theorem sqlite4096_header_reserved :
    (File.Header.read? sqlite4096View).map (·.reserved) = some 0 := by
  rfl

/-- Existing concrete 4096-byte storage page holding the same bytes. -/
def sqlite4096ChunkPage : Silmaril.ChunkPage := Silmaril.ChunkPage.ofListLE sqlite4096Bytes

@[simp] theorem sqlite4096ChunkPage_toListLE :
    Silmaril.StoragePage.toListLE sqlite4096ChunkPage = sqlite4096Bytes := by
  change sqlite4096ChunkPage.toListLE = sqlite4096Bytes
  rw [sqlite4096ChunkPage]
  exact Silmaril.ChunkPage.toListLE_ofListLE sqlite4096Bytes (by rfl)

def sqlite4096ChunkView : TreeView := TreeView.ofStoragePage sqlite4096ChunkPage

/-- The concrete `ChunkPage` bytes are the same valid 4 KiB SQLite header when read through the
page-tree adapter and the generic header reader. -/
theorem sqlite4096_chunk_header_pageSize :
    (File.Header.read? sqlite4096ChunkView).map (·.pageSize) = some 4096 := by
  have hread : File.Header.read? sqlite4096ChunkView = File.Header.read? sqlite4096View := by
    apply TreeView.headerRead?_eq_of_byte
    · simp [sqlite4096ChunkView, sqlite4096View, sqlite4096Store, TreeView.ofStoragePage, TreeView.full]
    · intro offset
      simp [sqlite4096ChunkView, sqlite4096View, sqlite4096Store, TreeView.ofStoragePage]
  rw [hread]
  exact sqlite4096_header_pageSize

/-- The concrete `ChunkPage` comparison also preserves the reserved-byte field. -/
theorem sqlite4096_chunk_header_reserved :
    (File.Header.read? sqlite4096ChunkView).map (·.reserved) = some 0 := by
  have hread : File.Header.read? sqlite4096ChunkView = File.Header.read? sqlite4096View := by
    apply TreeView.headerRead?_eq_of_byte
    · simp [sqlite4096ChunkView, sqlite4096View, sqlite4096Store, TreeView.ofStoragePage, TreeView.full]
    · intro offset
      simp [sqlite4096ChunkView, sqlite4096View, sqlite4096Store, TreeView.ofStoragePage]
  rw [hread]
  exact sqlite4096_header_reserved

end Silmaril.Formats.Sqlite.PageTree.Header.Checks
