module

public import Silmaril.Prelude.Bytes.Defs
public import Silmaril.Formats.Bytes

/-!
# Kernel-reducing SQLite page trees

This module is a storage backend, not a full SQLite file checker.  It stores bytes as a
left-balanced `KBytes.ofChunks` tree whose leaves are canonical 512-byte little-endian natural
numbers.  SQLite pages are groups of `2^pageExp` adjacent 512-byte chunks, so the supported page
sizes are `512 * 2^pageExp` for `pageExp ≤ 7` (512 through 65536 bytes).

Index conventions used by the API below:

* File byte offsets are 0-based physical offsets.
* SQLite page numbers are 1-based.
* Byte offsets inside a page are 0-based physical offsets in `[0, pageSize)`.
* Usable-page offsets are 0-based logical offsets in `[0, usableSize)`, where the final
  `reserved` bytes of each physical page are omitted from the usable tail.
* Multi-byte `readLE?` is little-endian (byte at the lowest address has weight `256^0`).
  `readBE?` is big-endian (byte at the lowest address is most significant).

Theorems connecting the chunk tree to byte-list and `ByteArray` observations live in
`Silmaril.Formats.Sqlite.PageTree.Thms`.
-/

@[expose] public section

namespace Silmaril.Formats.Sqlite.PageTree

/-- Canonical storage chunk size. SQLite's minimum page size is one chunk. -/
def chunkSize : Nat := 512

/-- Pack successive `c`-byte windows into little-endian naturals, bounded by explicit fuel. -/
def packChunksAux (c : Nat) : Nat → List UInt8 → List Nat
  | 0, _ => []
  | fuel + 1, bytes =>
      if bytes = [] then []
      else KBytes.leVal (bytes.take c) :: packChunksAux c fuel (bytes.drop c)

/-- Pack a byte list into little-endian `c`-byte chunks.  The last chunk may be partial. -/
def packChunks (c : Nat) (bytes : List UInt8) : List Nat :=
  packChunksAux c bytes.length bytes

/-- Big-endian value of an already materialized short byte window. -/
def beVal (bytes : List UInt8) : Nat :=
  bytes.foldl (fun acc byte => acc * 256 + byte.toNat) 0

/-- A checked SQLite page-size/reserved-tail configuration.

`pageExp = 0` gives 512-byte pages and `pageExp = 7` gives 65536-byte pages.
`reserved` counts bytes at the physical end of every page that are not part of the logical usable
page area. -/
structure Config where
  pageExp : Nat
  pageExp_le : pageExp ≤ 7
  reserved : Nat
  reserved_le : reserved ≤ chunkSize * 2 ^ pageExp

namespace Config

/-- Number of canonical 512-byte chunks per SQLite page. -/
def pageChunks (cfg : Config) : Nat := 2 ^ cfg.pageExp

/-- Physical SQLite page size, in bytes. -/
def pageSize (cfg : Config) : Nat := chunkSize * cfg.pageChunks

/-- Bytes available to SQLite page payloads before the reserved tail. -/
def usableSize (cfg : Config) : Nat := cfg.pageSize - cfg.reserved

/-- Map a 1-based SQLite page number and an in-page physical byte offset to a 0-based file offset. -/
def physicalOffset (cfg : Config) (pageNumber byteOffset : Nat) : Nat :=
  (pageNumber - 1) * cfg.pageSize + byteOffset

/-- Map a dense offset in the concatenation of usable page areas to its physical file offset.
Returns `none` when the usable area is empty. -/
def usableLogicalToPhysical? (cfg : Config) (logicalOffset : Nat) : Option Nat :=
  if cfg.usableSize = 0 then none
  else
    let pageIndex := logicalOffset / cfg.usableSize
    let inPage := logicalOffset % cfg.usableSize
    some (pageIndex * cfg.pageSize + inPage)

end Config

/-- Kernel byte storage with a cached logical length.  Constructors in `Thms` build this from
byte lists using 512-byte natural chunks. -/
structure Store where
  bytes : KBytes
  wf : bytes.wf = true
  logicalLen : Nat
  len_eq : bytes.len = logicalLen

namespace Store

/-- Logical bytes represented by the store. -/
def toList (store : Store) : List UInt8 := store.bytes.toList

/-- Byte at a 0-based physical file offset. -/
def byte? (store : Store) (offset : Nat) : Option UInt8 :=
  if offset < store.logicalLen then store.bytes.get? offset else none

/-- Little-endian read of `width` bytes at a physical file offset.
Bounds are exact: `some` only when `offset + width ≤ logicalLen`. -/
def readLE? (store : Store) (offset width : Nat) : Option Nat :=
  if offset + width ≤ store.logicalLen then store.bytes.readLE offset width else none

/-- Big-endian read of `width` bytes at a physical file offset.
This folds only the requested window, not the whole file. -/
def readBE? (store : Store) (offset width : Nat) : Option Nat :=
  if offset + width ≤ store.logicalLen then
    (List.range width).foldlM (fun acc i => do
      pure (acc * 256 + (← store.byte? (offset + i)).toNat)) 0
  else none

end Store

/-- A page view over a shared store.  `logicalPageCount` may be less than the physical page count
when a SQLite header's authoritative logical count excludes trailing complete pages. -/
structure Image where
  cfg : Config
  store : Store
  logicalPageCount : Nat

namespace Image

/-- Complete physical pages present in the backing store. -/
def physicalPageCount (image : Image) : Nat := image.store.logicalLen / image.cfg.pageSize

/-- The physical page array is exact when no trailing partial page bytes are present. -/
def physicalAligned (image : Image) : Prop := image.store.logicalLen % image.cfg.pageSize = 0

/-- The logical page count is coherent with the physical page array. -/
def logicalWithinPhysical (image : Image) : Prop := image.logicalPageCount ≤ image.physicalPageCount

/-- Read a byte from a 1-based SQLite page number and a 0-based physical offset in that page. -/
def pageByte? (image : Image) (pageNumber byteOffset : Nat) : Option UInt8 :=
  if pageNumber = 0 ∨ image.logicalPageCount < pageNumber ∨ image.cfg.pageSize ≤ byteOffset then
    none
  else
    image.store.byte? (image.cfg.physicalOffset pageNumber byteOffset)

/-- Read from the usable prefix of a page, excluding the reserved physical tail. -/
def usableByte? (image : Image) (pageNumber usableOffset : Nat) : Option UInt8 :=
  if image.cfg.usableSize ≤ usableOffset then none else image.pageByte? pageNumber usableOffset

/-- Read from a dense logical stream formed by concatenating every page's usable prefix. -/
def usableLogicalByte? (image : Image) (logicalOffset : Nat) : Option UInt8 := do
  if _h : image.cfg.usableSize = 0 then none else
    let pageIndex := logicalOffset / image.cfg.usableSize
    let inPage := logicalOffset % image.cfg.usableSize
    image.usableByte? (pageIndex + 1) inPage

/-- Little-endian read within one physical page. -/
def pageReadLE? (image : Image) (pageNumber byteOffset width : Nat) : Option Nat :=
  if pageNumber = 0 ∨ image.logicalPageCount < pageNumber ∨ image.cfg.pageSize < byteOffset + width then
    none
  else
    image.store.readLE? (image.cfg.physicalOffset pageNumber byteOffset) width

/-- Big-endian read within one physical page. -/
def pageReadBE? (image : Image) (pageNumber byteOffset width : Nat) : Option Nat :=
  if pageNumber = 0 ∨ image.logicalPageCount < pageNumber ∨ image.cfg.pageSize < byteOffset + width then
    none
  else
    image.store.readBE? (image.cfg.physicalOffset pageNumber byteOffset) width

end Image

end Silmaril.Formats.Sqlite.PageTree
