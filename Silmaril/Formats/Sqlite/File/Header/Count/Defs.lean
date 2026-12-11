module

public import Silmaril.Formats.Sqlite.File.Image.Defs

/-! # Initialized main-file geometry and counts

[SQLite §§1.3.2–1.3.7](https://www.sqlite.org/fileformat.html#the_database_header).
The extent is a known byte length of one image. These predicates do not
establish that a backend supplies the bytes or that a WAL has been applied.
-/

@[expose] public section
namespace Silmaril.Formats.Sqlite.File.Header

/-- The trailer belongs to every storage page, including page one. -/
def ValidGeometry (h : Header) : Prop :=
  validPageSize h.pageSize = true ∧ h.reserved < 256 ∧ 480 ≤ h.usableSize
  deriving Decidable

/-- With unknown extent, only a current, nonzero header count is available.
Even that observation alone cannot establish that the file is long enough. -/
def inHeaderCount? (h : Header) : Option Nat :=
  if h.pageCountValid then some h.rawPageCount else none

/-- Logical size selection, before checking it against the physical count. -/
def effectiveCount (h : Header) (physical : Nat) : Nat :=
  if h.pageCountValid then h.rawPageCount else physical

/-- Descriptor admission on a known extent. Extra complete pages may trail
the logical database. The final three bounds are the existing image guards. -/
def Counts (h : Header) (extent logical physical : Nat) : Prop :=
  h.ValidGeometry ∧ extent = physical * h.pageSize ∧
  logical = h.effectiveCount physical ∧
  0 < logical ∧ logical ≤ physical ∧ physical ≤ 4294967294 ∧
  h.freelistCount ≤ logical ∧ h.freelistTrunk ≤ logical ∧ h.largestRoot ≤ logical

/-- Returns (logical page count, physical page count). No rounding of a
partial page or fallback from an authoritative but oversized count. -/
def counts? (h : Header) (extent : Nat) : Option (Nat × Nat) :=
  let physical := extent / h.pageSize
  let logical := h.effectiveCount physical
  if h.ValidGeometry ∧ extent % h.pageSize = 0 ∧
      0 < logical ∧ logical ≤ physical ∧ physical ≤ 4294967294 ∧
      h.freelistCount ≤ logical ∧ h.freelistTrunk ≤ logical ∧ h.largestRoot ≤ logical then
    some (logical, physical)
  else none

end Silmaril.Formats.Sqlite.File.Header
