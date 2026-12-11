module

public import Silmaril.Formats.Sqlite.RollbackJournal.PageRead.Defs
public import Silmaril.Formats.Sqlite.RollbackJournal.Thms
public import Silmaril.Prelude.Pages.Read.Thms
import Silmaril.Proofs.Formats.Sqlite.RollbackJournal.PageRead.Sparse

/-! # Sparse journal page observations and exact conditions for full coverage -/

public section
namespace Silmaril.Formats.Sqlite.RollbackJournal.Valid

variable {b : ByteArray} {j : Journal} (v : Valid b j)
include v

theorem pageRead_iff (p : Nat) (bs : List UInt8) :
    j.pageRead p = some bs ↔ ∃ rec ∈ j.records, rec.number = p ∧ rec.page.materialize.toList = bs :=
  Silmaril.Proofs.Formats.Sqlite.RollbackJournal.PageRead.read_iff v p bs

theorem pageRead_success {first : Segment} (head : j.segments.head? = some first)
    {p : Nat} {bs : List UInt8} (read : j.pageRead p = some bs) :
    0 < first.header.pageSize ∧ 0 < p ∧ p ≤ first.header.originalSize ∧
      p ≠ Locking.lockBytePage first.header.pageSize ∧ bs.length = first.header.pageSize :=
  Silmaril.Proofs.Formats.Sqlite.RollbackJournal.PageRead.success v head read

/-- Exact equality with an independently supplied reader requires agreement
on every recorded page and coverage of every page that reader exposes. -/
theorem pageRead_equiv_iff (original : PageRead) :
    PageRead.Equiv j.pageRead original ↔
      (∀ rec ∈ j.records, original rec.number = some rec.page.materialize.toList) ∧
      (∀ p, (original p).isSome → ∃ rec ∈ j.records, rec.number = p) :=
  Silmaril.Proofs.Formats.Sqlite.RollbackJournal.PageRead.equiv_iff v original

end Silmaril.Formats.Sqlite.RollbackJournal.Valid
