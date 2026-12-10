module

public import Silmaril.Formats.Sqlite.PageTree.Thms

/-!
# Kernel-evaluation checks for SQLite page trees

These are small in-kernel computations over the page-tree backend.  They are examples of bounded
byte observations only; they are not SQLite database validation claims.
-/

set_option maxRecDepth 20000

@[expose] public section

namespace Silmaril.Formats.Sqlite.PageTree.Checks

open Silmaril.Formats.Sqlite.PageTree

/-- A single 512-byte SQLite-like header page.  Only header bytes used by the checks are populated;
this fixture is not claimed to be a complete valid database. -/
def sqliteHeaderByte : Nat → UInt8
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
  | 16 => 2   -- page size high byte: 0x0200 = 512, big-endian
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

def sqlite512Bytes : List UInt8 := (List.range 512).map sqliteHeaderByte

def cfg512 : Config :=
  { pageExp := 0, pageExp_le := by decide, reserved := 0, reserved_le := by decide }

def sqlite512Image : Image :=
  { cfg := cfg512, store := Store.ofList sqlite512Bytes, logicalPageCount := 1 }

/-- Big-endian page-size field at bytes 16..17 is 512. -/
theorem sqlite512_pageSize_be : sqlite512Image.pageReadBE? 1 16 2 = some 512 := by
  rfl

/-- The same two bytes read little-endian are `2`; endianness is explicit in the API. -/
theorem sqlite512_pageSize_le : sqlite512Image.pageReadLE? 1 16 2 = some 2 := by
  rfl

/-- The last byte of the single 512-byte chunk is addressable as physical page data. -/
theorem sqlite512_last_byte : sqlite512Image.pageByte? 1 511 = some 0 := by
  rfl

/-- Out-of-page offsets are rejected. -/
theorem sqlite512_oob_page_offset : sqlite512Image.pageByte? 1 512 = none := by
  rfl

/-- This fixture has exactly one complete physical page. -/
theorem sqlite512_physical_pages : sqlite512Image.physicalPageCount = 1 := by
  rfl

/-- Patterned bytes for scale checks: deterministic, public, and cheap to reduce. -/
def patternBytes (n : Nat) : List UInt8 :=
  (List.range n).map fun i => UInt8.ofNat ((37 * i + 11) % 256)

/-- Four 512-byte chunks per page, two physical/logical pages, with a 16-byte reserved tail. -/
def cfg2048Reserved16 : Config :=
  { pageExp := 2, pageExp_le := by decide, reserved := 16, reserved_le := by decide }

def scale4096Image : Image :=
  { cfg := cfg2048Reserved16, store := Store.ofList (patternBytes 4096), logicalPageCount := 2 }

/-- Representative scale: 4096 bytes = eight canonical chunks = two 2048-byte pages. -/
theorem scale4096_physical_pages : scale4096Image.physicalPageCount = 2 := by
  rfl

/-- A lookup in page 2, chunk 2 of that page (physical offset 2048 + 513). -/
theorem scale4096_page2_chunk2_lookup : scale4096Image.pageByte? 2 513 = some 48 := by
  rfl

/-- The usable stream skips the 16-byte reserved tail of page 1 before entering page 2. -/
theorem scale4096_usable_cross_page : scale4096Image.usableLogicalByte? 2032 = some 11 := by
  rfl

/-- The first reserved-tail offset is not part of the usable page view. -/
theorem scale4096_reserved_tail_blocked : scale4096Image.usableByte? 2 2032 = none := by
  rfl

/-- Multi-byte big-endian bounded read within page 2. -/
theorem scale4096_be_read : scale4096Image.pageReadBE? 2 10 3 = some 8233671 := by
  rfl

end Silmaril.Formats.Sqlite.PageTree.Checks
