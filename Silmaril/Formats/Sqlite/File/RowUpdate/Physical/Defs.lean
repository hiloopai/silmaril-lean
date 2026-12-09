module

public import Silmaril.Formats.Sqlite.File.PagePatch.Defs
public import Silmaril.Formats.Sqlite.Integrity.Overflow.Defs

/-! Physical edits for the final field of a table-leaf record. The caller
must establish the cell's identity, record framing and exclusive ownership.
This layer has no catalog authority and performs no file I/O. -/

@[expose] public section
namespace Silmaril.Formats.Sqlite.File.RowUpdate.Physical

open Integrity.Overflow

/-- Page-relative start of the record and the number of bytes before the
field. The field must start in the local payload. -/
structure Site where
  leaf : Nat
  offset : Nat
  skip : Nat

def part (page offset start count : Nat) (old new : Bytes) : PagePatch :=
  ⟨page, offset, ⟨old.data.extract start (start + count)⟩,
    ⟨new.data.extract start (start + count)⟩⟩

/-- Reconstruct the existing split, preserving the local prefix, all
four-byte overflow links and the unused suffix of the final page. -/
def patches? (image : Image) (site : Site) (old new : Bytes) : Option (List PagePatch) := do
  guard (old.length > 0 && old.length == new.length)
  let page ← image.usablePage? site.leaf
  let g : Geometry := ⟨image.header.pageSize, page.length, image.pageCount⟩
  let size := site.skip + old.length
  let kept := localSize .tableLeaf page.length size
  guard (site.skip < kept && size ≤ 65536 && page.length ≥ 480)
  let payload ← readPayload? (.ofBytes image.source) g page .tableLeaf site.offset size
  guard (!payload.pages.contains site.leaf)
  let mut pos := kept - site.skip
  let mut edits := [part site.leaf (site.offset + site.skip) 0 pos old new]
  for number in payload.pages do
    let count := min g.content (old.length - pos)
    edits := part number 4 pos count old new :: edits
    pos := pos + count
  guard (pos == old.length)
  return edits.reverse

/-- Any failed comparison discards the entire candidate. -/
def apply? (image : Image) : List PagePatch → Option Bytes
  | [] => some image.source
  | patch :: rest => do
    let source ← patch.apply? image
    apply? { image with source } rest

end Silmaril.Formats.Sqlite.File.RowUpdate.Physical
