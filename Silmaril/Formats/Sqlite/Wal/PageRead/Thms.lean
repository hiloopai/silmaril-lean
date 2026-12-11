module

public import Silmaril.Formats.Sqlite.Wal.PageRead.Defs
public import Silmaril.Formats.Sqlite.Wal.Wire.Thms
public import Silmaril.Prelude.Pages.Read.Thms
import Silmaril.Proofs.Formats.Sqlite.Wal.PageRead.Overlay

/-! # Page observations at a coherent WAL end mark -/

public section
namespace Silmaril.Formats.Sqlite.Wal.Snapshot.Coherent

variable {s : Snapshot} (c : s.Coherent)
include c

theorem pageRead_hasCount : PageRead.HasCount s.pageRead s.size :=
  Silmaril.Proofs.Formats.Sqlite.Wal.PageRead.count c

theorem pageRead_success {p : Nat} {bs : List UInt8} (read : s.pageRead p = some bs) :
    0 < s.header.pageSize ∧ 0 < p ∧ bs.length = s.header.pageSize :=
  Silmaril.Proofs.Formats.Sqlite.Wal.PageRead.success c read

/-- A hit reads the exact raw frame view, even when a page is written repeatedly. -/
theorem pageRead_frame {p k : Nat} (lo : 0 < p) (hi : p ≤ s.size)
    (last : latest s.wal s.header s.mark p = some k) :
    ∃ f, (Wire.Raw.mk s.wal).frame? k = some f ∧ f.pageNumber = p ∧
      s.pageRead p = some f.page.materialize.toList :=
  Silmaril.Proofs.Formats.Sqlite.Wal.PageRead.hit c lo hi last

/-- The base is a separate byte image. Coverage is part of coherence. -/
theorem pageRead_base {p : Nat} (lo : 0 < p) (hi : p ≤ s.size)
    (absent : ¬ InLog s.wal s.header s.mark p) :
    s.pageRead p = PageRead.ofByteArray s.header.pageSize s.base p :=
  Silmaril.Proofs.Formats.Sqlite.Wal.PageRead.miss c lo hi absent

theorem pageRead_trimmed : PageRead.Equiv s.trimmed.pageRead s.pageRead := by
  intro p
  simp only [Snapshot.pageRead, c.trimmed_page?, show s.trimmed.header = s.header from rfl]

end Silmaril.Formats.Sqlite.Wal.Snapshot.Coherent
