module

public import Silmaril.Formats.Sqlite.File.Defs
public import Silmaril.Prelude.Pages.Defs

/-! # SQLite page collection via `KBytesPage` and `PageColl`

SQLite database pages are fixed-size byte buffers whose size is recorded in the
file header.  This module wires the existing `Image.page?` observation interface
into the shared `KBytesPage` / `PageColl` abstraction from
`Silmaril.Prelude.Pages` (#6714 / #6720).

## `kbytesPageOfList`

Build a `KBytesPage n` from a byte list by packing the bytes into a single
`KBytes` leaf via `KBytes.leVal`.  The function takes an explicit `n` and an
arbitrary byte list; well-formedness (`bytes.wf = true`, `bytes.len = n`) holds
by construction from `KBytes.leaf`.

The roundtrip `PageLike.toList (kbytesPageOfList n bs) = bs` requires
`bs.length = n` and is proved in `PageLike.Thms` (where the theorem-import
prerequisites are available).

## `Image.toPageColl`

Convert a parsed SQLite `Image` to a `KTokens (KBytesPage image.header.pageSize)`.
This type carries a `PageColl` instance (via `instPageCollKTokens`), so callers
can use `PageColl.size`, `PageColl.get?`, and `PageColl.toList` uniformly.

Page k (0-indexed) corresponds to SQLite page k+1 (1-based).

## Page-size validity

`validPageSize` from `File.Defs` accepts exactly
`[512, 1024, 2048, 4096, 8192, 16384, 32768, 65536]`.
65536 is encoded in the SQLite header as the big-endian 16-bit value 1;
`parseHeader?` decodes it back.

## Index conventions

SQLite page *numbers* are 1-based (`Image.page?` takes a 1-based number).
`KTokens` indices are 0-based.  `Image.toPageColl` maps collection index k
to SQLite page number k+1. -/

@[expose] public section

namespace Silmaril.Formats.Sqlite.File

open Silmaril

-- -------------------------------------------------------------------------
-- Building a KBytesPage from a byte list
-- -------------------------------------------------------------------------

/-- Build a `KBytesPage n` from a byte list by packing the bytes into a single
`KBytes` leaf via `KBytes.leVal`.

Well-formedness holds by construction: `KBytes.leaf n v` always has `wf = true`
and `len = n`.  The roundtrip
`PageLike.toList (kbytesPageOfList n bs) = bs` holds when `bs.length = n`
and is proved in `Silmaril.Formats.Sqlite.File.PageLike.Thms`. -/
def kbytesPageOfList (n : Nat) (bs : List UInt8) : KBytesPage n :=
  ⟨KBytes.leaf n (KBytes.leVal bs), rfl, rfl⟩

-- -------------------------------------------------------------------------
-- Page collection over a full SQLite image
-- -------------------------------------------------------------------------

/-- Extract page `number` (1-based SQLite numbering) from `image` as a
`KBytesPage image.header.pageSize`.  Returns `none` only when `number` is out of
range; in-range pages are always `some` for a valid `Image`. -/
def Image.pageKBytesPage? (image : Image) (number : Nat) :
    Option (KBytesPage image.header.pageSize) :=
  match image.page? number with
  | none => none
  | some view =>
    some (kbytesPageOfList image.header.pageSize view.materialize.toList)

/-- Convert a parsed `Image` to a `KTokens (KBytesPage image.header.pageSize)`.

The result carries a `PageColl` instance via `instPageCollKTokens`, so size,
indexed lookup and list conversion are available through the `PageColl` interface.

Page k (0-indexed) holds the bytes of SQLite page k+1 (1-based).
In-range calls to `Image.page?` are always `some`; the `none` branch
produces a zero page and is unreachable for well-formed images. -/
def Image.toPageColl (image : Image) : KTokens (KBytesPage image.header.pageSize) :=
  KTokens.ofList ((List.range image.pageCount).map fun k =>
    match image.page? (k + 1) with
    | none => KBytesPage.zeros image.header.pageSize
    | some view =>
      kbytesPageOfList image.header.pageSize view.materialize.toList)

-- -------------------------------------------------------------------------
-- Page-size configuration
-- -------------------------------------------------------------------------

/-- A validated SQLite page-size configuration.

`size` is constrained to one of `[512,1024,2048,4096,8192,16384,32768,65536]`
by `valid : validPageSize size = true`. -/
structure SqlitePageSizeConfig where
  size  : Nat
  valid : validPageSize size = true

/-- The default SQLite page size configuration: 4096 bytes. -/
def defaultSqlitePageSizeConfig : SqlitePageSizeConfig := ⟨4096, by rfl⟩

end Silmaril.Formats.Sqlite.File
