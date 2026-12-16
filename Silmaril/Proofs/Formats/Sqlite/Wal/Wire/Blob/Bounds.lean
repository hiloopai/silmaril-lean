module
public import Silmaril.Formats.Sqlite.Wal.Wire.Thms

public section
namespace Silmaril.Proofs.SqliteWal
open Formats.Sqlite.Wal

theorem frameFits {r : Wire.Raw} {k : Nat} {v : Wire.Frame}
    (e : r.frame? k = some v) :
    frameOffset (Header.read r.source) k + frameSize (Header.read r.source) ≤ r.source.size := by
  obtain ⟨_, _, _, _, _, source, start, len⟩ := Wire.Raw.frame?_fields e
  have h := v.page.bounded
  change v.page.start + v.page.length ≤ v.page.source.data.size at h
  rw [start, len, source] at h
  unfold frameSize
  omega

theorem covers (s : Snapshot)
    (h : ∀ j < s.size, (j + 1) * s.header.pageSize ≤ s.base.size ∨
      (latest s.wal s.header s.mark (j + 1)).isSome) :
    BaseCovers s.wal s.header s.mark s.size s.base := by
  intro p hp hi missing
  have e := h (p - 1) (by omega)
  rw [Nat.sub_add_cancel hp] at e
  have absent := (latest_none_iff s.wal s.header s.mark p).mpr
    (fun k lo top eq => missing ⟨k, lo, top, eq⟩)
  simpa [absent] using e

end Silmaril.Proofs.SqliteWal
