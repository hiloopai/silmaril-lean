module

public import Silmaril.Formats.Sqlite.File.Header.Raw.Defs
public import Silmaril.Formats.Sqlite.File.Header.Count.Defs
public import Silmaril.Formats.Sqlite.File.PageRead.Defs

/-! # Header observations before and after choosing a page size -/

@[expose] public section
namespace Silmaril.Formats.Sqlite.File.Header

universe u

/-- Bootstrap from a partial byte source even without a known file extent.
No padding, guessing the page width, or reading beyond the header. -/
def Raw.readFrom? {α : Type u} [PageRead.ByteSource α] (src : α) (off : Nat) : Option Raw := do
  Raw.decode? (← PageRead.readExact? src off 100).toByteArray

/-- Page one must be complete at the supplied width and its header must
declare that same width. This operation makes no other page requests. -/
def readPageOne? (size : Nat) (read : PageRead) : Option Header := do
  let bs ← read 1
  if bs.length ≠ size then none else do
    let h ← parseHeader? (Bytes.ofList bs)
    if h.pageSize = size then some h else none

/-- Local observation only. `PageRead.Consistent`, `PageRead.HasCount` and
`Header.Counts` are independent obligations on the source and extent. -/
def OnPageOne (size : Nat) (read : PageRead) (h : Header) : Prop :=
  h.pageSize = size ∧ ∃ bs, read 1 = some bs ∧ bs.length = size ∧
    parseHeader? (Bytes.ofList bs) = some h

end Silmaril.Formats.Sqlite.File.Header
