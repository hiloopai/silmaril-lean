module

public import Silmaril.Formats.Sqlite.RollbackJournal.Defs
import Silmaril.Proofs.Formats.Sqlite.RollbackJournal.Laws

/-! # SQLite rollback journal wire conformance -/

public section
namespace Silmaril.Formats.Sqlite.RollbackJournal

/-- For legal page sizes the documented inclusive sample bound agrees with the pager. -/
theorem sample_iff {size : Nat} (ok : File.validPageSize size) (i : Nat) (pos : 0 < i) :
    i ≤ (size - 1) / 200 ↔ 200 * i ≤ size :=
  Silmaril.Proofs.Formats.Sqlite.RollbackJournal.sample_iff ok i pos

/-- Exact page interval and both stored words. -/
theorem Raw.record?_fields {r : Raw} {size off : Nat} {rec : Record}
    (read : r.record? size off = some rec) :
    let v := File.View.ofByteArray r.source
    v.be? off 4 = some rec.number ∧
      rec.page.source.data = r.source ∧ rec.page.start = off + 4 ∧ rec.page.length = size ∧
      (v.be? (off + 4 + size) 4).map Nat.toUInt32 = some rec.stored :=
  Silmaril.Proofs.Formats.Sqlite.RollbackJournal.record_fields read

/-- Every declared record is present, in its physical position. -/
theorem Raw.segment?_order {r : Raw} {stop off : Nat} {s : Segment}
    (read : r.segment? stop off = some s) :
    let start := off + s.header.sector
    let n := s.header.recordCount (r.source.size - start)
    s.offset = off ∧ r.header? off = some s.header ∧ s.records.length = n ∧
      s.dataEnd ≤ stop ∧ stop ≤ r.source.size ∧
      s.records.map some = (List.range n).map
        (fun i => r.record? s.header.pageSize (start + i * s.header.recordSize)) :=
  Silmaril.Proofs.Formats.Sqlite.RollbackJournal.segment_order read

/-- The traversal finds exactly the consecutive layouts. -/
theorem Raw.segments?_iff (r : Raw) (stop off : Nat) (ss : List Segment) :
    r.segments? stop off = some ss ↔ Layout r stop off ss :=
  Silmaril.Proofs.Formats.Sqlite.RollbackJournal.segments_iff r stop off ss

/-- Soundness and completeness for the strict, byte-bounded profile. -/
theorem recognize?_iff (maxBytes : Nat) (b : ByteArray) (j : Journal) :
    recognize? maxBytes b = some j ↔ b.size ≤ maxBytes ∧ Valid b j :=
  Silmaril.Proofs.Formats.Sqlite.RollbackJournal.recognize_iff maxBytes b j

/-- Page numbers are unique across the entire journal. -/
theorem Valid.nodup {b : ByteArray} {j : Journal} (v : Valid b j) :
    (j.records.map (·.number)).Nodup :=
  Silmaril.Proofs.Formats.Sqlite.RollbackJournal.nodup v

/-- Page lookup loses no record, even across segment boundaries. -/
theorem Valid.page?_iff {b : ByteArray} {j : Journal} (v : Valid b j) (p : Nat) (page : File.View) :
    j.page? p = some page ↔ ∃ rec ∈ j.records, rec.number = p ∧ rec.page = page :=
  Silmaril.Proofs.Formats.Sqlite.RollbackJournal.page_iff v p page

/-- Journal pages are sparse full pages in the original database geometry. -/
theorem Valid.page?_bounds {b : ByteArray} {j : Journal} (v : Valid b j) {p : Nat} {page : File.View}
    (hit : j.page? p = some page) :
    ∃ first, j.segments.head? = some first ∧ 0 < p ∧ p ≤ first.header.originalSize ∧
      p ≠ Locking.lockBytePage first.header.pageSize ∧ page.length = first.header.pageSize :=
  Silmaril.Proofs.Formats.Sqlite.RollbackJournal.page_bounds v hit

theorem Valid.unique {b : ByteArray} {j j' : Journal} (v : Valid b j) (w : Valid b j') : j = j' :=
  Option.some.inj (((recognize?_iff b.size b j).mpr ⟨by omega, v⟩).symm.trans
    ((recognize?_iff b.size b j').mpr ⟨by omega, w⟩))

/-- Rounding advances less than one sector and never overlaps record data. -/
theorem Segment.next_bounds (s : Segment) (pos : 0 < s.header.sector) :
    s.dataEnd ≤ s.next ∧ s.next < s.dataEnd + s.header.sector ∧
      s.next % s.header.sector = 0 :=
  Silmaril.Proofs.Formats.Sqlite.RollbackJournal.next_bounds s pos

end Silmaril.Formats.Sqlite.RollbackJournal
