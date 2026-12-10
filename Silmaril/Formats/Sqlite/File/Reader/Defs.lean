module

public import Silmaril.Formats.Sqlite.File.Defs
public import Silmaril.Formats.Sqlite.Integrity.Ownership.Defs

/-! # Shared immutable SQLite page-reader primitives

This module adds typed, operation-neutral accessors on top of the existing
`File.Image` parser.  It does not introduce a byte-snapshot wrapper and does
not replace `File.parse?`, `Image.page?`, `Image.usablePage?` or
`File.freelist?`; callers keep those representational choices.

The helpers here are deliberately small seams used by tools that inspect a
SQLite database image before deciding whether a higher-level operation (for
example VACUUM or integrity checking) is supported.  Structural support,
logical validity and publication/admission policy remain caller concerns.
-/
@[expose] public section
namespace Silmaril.Formats.Sqlite

namespace File.Reader

/-- Typed failures for shared binary-image access or local page-accounting.
`unsupported` feature decisions belong above this layer. -/
inductive Failure where
  | pageOutOfBounds (page : Nat)
  | reservedPageClaim (page : Nat)
  | schemaPageClaim
  | pageLayout (page : Nat)
  | pageKind (page : Nat) (byte : Nat)
  | invalidFreelist
  | duplicatePage (page : Nat)
  | unaccountedPages (pages : List Nat)
  deriving DecidableEq, Repr

def fromOption {α : Type} (failure : Failure) : Option α → Except Failure α
  | some value => .ok value
  | none => .error failure

/-- The page number is in the authoritative logical page range of the image. -/
def pageInBounds (image : File.Image) (page : Nat) : Bool :=
  page != 0 && page ≤ image.pageCount

/-- Pages that may not be claimed by a b-tree, overflow chain or freelist.
This is a claim-admission predicate, not a generic geometry invariant. -/
def reservedClaimPage (image : File.Image) (page : Nat) : Bool :=
  page == image.header.lockPage || image.header.isPointerMapPage page

/-- Check that a page may be claimed by a b-tree, overflow chain or freelist. -/
def requireClaimablePage (image : File.Image) (page : Nat) : Except Failure Unit := do
  if !pageInBounds image page then throw (.pageOutOfBounds page)
  if reservedClaimPage image page then throw (.reservedPageClaim page)

/-- Page one's b-tree header follows the 100-byte database header; all other
b-tree pages start at byte zero. -/
def btreeHeaderOffset (page : Nat) : Nat := if page = 1 then 100 else 0

inductive BtreePageKind where
  | indexInterior
  | tableInterior
  | indexLeaf
  | tableLeaf
  deriving BEq, DecidableEq, Repr

namespace BtreePageKind

def ofByte? : Nat → Option BtreePageKind
  | 2 => some .indexInterior
  | 5 => some .tableInterior
  | 10 => some .indexLeaf
  | 13 => some .tableLeaf
  | _ => none

def headerSize : BtreePageKind → Nat
  | .indexInterior | .tableInterior => 12
  | .indexLeaf | .tableLeaf => 8

end BtreePageKind

/-- The common b-tree page header fields, decoded from an already-bounded page.
`rightMost` is present exactly for interior pages. -/
structure BtreePageHeader where
  page : Nat
  offset : Nat
  kind : BtreePageKind
  firstFreeblock : Nat
  cellCount : Nat
  contentStart : Nat
  fragmented : Nat
  rightMost : Option Nat
  deriving DecidableEq, Repr

/-- Read the b-tree page header while accounting for page one's 100-byte file
header.  This only decodes the shared header; cell and record interpretation
stay with the existing codecs/scanners. -/
def readBtreeHeader (image : File.Image) (pageNumber : Nat) : Except Failure BtreePageHeader := do
  let page ← fromOption (.pageOutOfBounds pageNumber) (image.usablePage? pageNumber)
  let offset := btreeHeaderOffset pageNumber
  let byte ← fromOption (.pageLayout pageNumber) (page.get? offset)
  let kind ← fromOption (.pageKind pageNumber byte.toNat) (BtreePageKind.ofByte? byte.toNat)
  let firstFreeblock ← fromOption (.pageLayout pageNumber) (page.be? (offset + 1) 2)
  let cellCount ← fromOption (.pageLayout pageNumber) (page.be? (offset + 3) 2)
  let contentStart ← fromOption (.pageLayout pageNumber) (page.be? (offset + 5) 2)
  let fragmented ← fromOption (.pageLayout pageNumber) (page.be? (offset + 7) 1)
  let rightMost ← match kind with
    | .indexInterior | .tableInterior =>
        pure (some (← fromOption (.pageLayout pageNumber) (page.be? (offset + 8) 4)))
    | .indexLeaf | .tableLeaf => pure none
  if offset + kind.headerSize + 2 * cellCount > image.header.usableSize then
    throw (.pageLayout pageNumber)
  return ⟨pageNumber, offset, kind, firstFreeblock, cellCount, contentStart, fragmented, rightMost⟩

namespace PageClaims

open Silmaril.Formats.Sqlite.Integrity.Ownership

/-- A root-only tree claim. Traversals that discover child pages should use
the same `Ownership.TreeClaim` representation with those pages included. -/
def rootOnly (root : Nat) : TreeClaim := ⟨root, []⟩

/-- The freelist claim the existing file-format traversal returns. -/
def freelist (image : File.Image) : Except Failure (File.Freelist × FreelistClaim) := do
  let list ← fromOption .invalidFreelist (File.freelist? image)
  return (list, FreelistClaim.ofFile list)

def ofRootsAndFreelist (roots : List Nat) (freelist : FreelistClaim) : Claims :=
  ⟨roots.map rootOnly, [], freelist⟩

end PageClaims

def firstDuplicateAux (seen : List Nat) : List Nat → Option Nat
  | [] => none
  | page :: rest => if seen.contains page then some page else firstDuplicateAux (page :: seen) rest

/-- First repeated page in a claim list, if any. -/
def firstDuplicate (pages : List Nat) : Option Nat := firstDuplicateAux [] pages

/-- Non-schema pages that may be owned by b-trees, overflow chains or freelist
entries.  Page 1 is kept distinct because sqlite_schema has special layout. -/
def nonSchemaClaimablePages (image : File.Image) : List Nat :=
  (List.range' 2 (image.pageCount - 1)).filter fun page => !reservedClaimPage image page

structure NonSchemaAccounting where
  roots : List Nat
  freelist : File.Freelist
  claims : Integrity.Ownership.Claims
  deriving DecidableEq, Repr

/-- Validate the common VACUUM/integrity seam where a caller supplies live
non-schema root pages and the file supplies the freelist.  The result says
only that those claims are bounded, unreserved, duplicate-free and cover every
non-schema claimable page exactly once; it does not decide whether the caller
supports the schema, row format, root remapping or publication mode. -/
def completeNonSchemaAccounting (image : File.Image) (roots : List Nat) :
    Except Failure NonSchemaAccounting := do
  let (freelist, freelistClaim) ← PageClaims.freelist image
  let claims := PageClaims.ofRootsAndFreelist roots freelistClaim
  for page in claims.pages do
    if page == 1 then throw .schemaPageClaim
    requireClaimablePage image page
  if let some duplicate := firstDuplicate claims.pages then throw (.duplicatePage duplicate)
  let missing := nonSchemaClaimablePages image |>.filter fun page => !claims.pages.contains page
  if !missing.isEmpty then throw (.unaccountedPages missing)
  return ⟨roots, freelist, claims⟩

end File.Reader
end Silmaril.Formats.Sqlite
