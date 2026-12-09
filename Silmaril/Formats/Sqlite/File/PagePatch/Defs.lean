module

public import Silmaril.Formats.Sqlite.File.Defs

/-! A physical edit to one SQLite page. The caller must separately establish
the meaning and ownership of the bytes. This operation has no file effects. -/

@[expose] public section
namespace Silmaril.Formats.Sqlite.File

/-- SQLite page numbers start at one. Offsets start at the first byte of the
page, including the 100-byte database header on page one. -/
structure PagePatch where
  number : Nat
  offset : Nat
  expected : Bytes
  replacement : Bytes

namespace PagePatch

def start (patch : PagePatch) (pageSize : Nat) : Nat :=
  (patch.number - 1) * pageSize + patch.offset

/-- Resolve the entire expected range within the usable part of a logical page. -/
def span? (patch : PagePatch) (image : Image) : Option View := do
  (← image.usablePage? patch.number).sub? patch.offset patch.expected.length

/-- Compare before copying. A stale, empty, out-of-bounds or resizing edit
returns no candidate. Only the addressed bytes are compared. -/
def apply? (patch : PagePatch) (image : Image) : Option Bytes := do
  let span ← patch.span? image
  if 0 < patch.expected.length ∧ patch.expected.length = patch.replacement.length ∧
      span.materialize = patch.expected then
    some ⟨patch.replacement.data.copySlice 0 image.source.data span.start patch.expected.length⟩
  else none

/-- The checked preimage and the entire byte-level effect, including every
other page, reserved tails and any physical bytes past the logical end. -/
structure Effect (patch : PagePatch) (image : Image) (out : Bytes) : Prop where
  page : 0 < patch.number ∧ patch.number ≤ image.pageCount
  usable : patch.offset + patch.expected.length ≤ image.header.usableSize
  bounded : patch.start image.header.pageSize + patch.expected.length ≤ image.source.length
  width : 0 < patch.expected.length ∧ patch.expected.length = patch.replacement.length
  preimage : image.source.data.extract (patch.start image.header.pageSize)
    (patch.start image.header.pageSize + patch.expected.length) = patch.expected.data
  length : out.length = image.source.length
  byte : ∀ i : Nat, let pos := patch.start image.header.pageSize
    out.data[i]? = if pos ≤ i ∧ i < pos + patch.expected.length then
      patch.replacement.data[i - pos]? else image.source.data[i]?

end PagePatch
end Silmaril.Formats.Sqlite.File
