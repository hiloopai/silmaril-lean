module

public import Silmaril.Formats.Sqlite.Wal.PageRead.Defs
public import Silmaril.Formats.Sqlite.Wal.Wire.Thms
import Silmaril.Formats.Sqlite.File.PageRead.Thms

public section
namespace Silmaril.Proofs.Formats.Sqlite.Wal.PageRead
open Silmaril.Formats.Sqlite Silmaril.Formats.Sqlite.Wal

theorem count {s : Snapshot} (c : s.Coherent) : Silmaril.PageRead.HasCount s.pageRead s.size := by
  intro p
  have := c.pageSize_pos
  simp [Snapshot.pageRead, show s.header.pageSize ≠ 0 by omega, Option.isSome_iff_ne_none,
    c.page?_eq_none_iff p]
  omega

theorem success {s : Snapshot} (c : s.Coherent) {p : Nat} {bs : List UInt8}
    (read : s.pageRead p = some bs) : 0 < s.header.pageSize ∧ 0 < p ∧ bs.length = s.header.pageSize := by
  have pos := c.pageSize_pos
  obtain ⟨lo, hi⟩ := (count c p).mp (by simp [read])
  obtain ⟨b, e, sz⟩ := c.page?_size lo hi
  simp [Snapshot.pageRead, show s.header.pageSize ≠ 0 by omega, e] at read
  exact ⟨pos, lo, by rw [← read, Array.length_toList]; exact sz⟩

theorem hit {s : Snapshot} (c : s.Coherent) {p k : Nat} (lo : 0 < p) (hi : p ≤ s.size)
    (last : latest s.wal s.header s.mark p = some k) :
    ∃ f, (Wire.Raw.mk s.wal).frame? k = some f ∧ f.pageNumber = p ∧
      s.pageRead p = some f.page.materialize.toList := by
  obtain ⟨lok, hk, name, gap⟩ := (latest_some_iff _ _ _ _ _).mp last
  have valid := c.frameValid lok hk
  have found := (Wire.Raw.frame?_isSome ⟨s.wal⟩ k).mpr
    ⟨lok, by simpa [← c.headerRead] using valid.2.1⟩
  obtain ⟨f, e⟩ := Option.isSome_iff_exists.mp found
  have fields := Wire.Raw.frame?_fields e
  dsimp only at fields
  rw [← c.headerRead] at fields
  obtain ⟨num, _, _, _, _, src, off, width⟩ := fields
  refine ⟨f, e, num.trans name, ?_⟩
  have := c.pageSize_pos
  simp [Snapshot.pageRead, show s.header.pageSize ≠ 0 by omega,
    c.page?_frame lo hi lok hk name gap, File.View.materialize, Silmaril.Formats.Bytes.toList,
    src, off, width, frameSize, Nat.add_assoc, Nat.add_comm frameHeaderSize]

theorem miss {s : Snapshot} (c : s.Coherent) {p : Nat} (lo : 0 < p) (hi : p ≤ s.size)
    (absent : ¬ InLog s.wal s.header s.mark p) :
    s.pageRead p = Silmaril.PageRead.ofByteArray s.header.pageSize s.base p := by
  have pos := c.pageSize_pos
  have eq : (p - 1) * s.header.pageSize + s.header.pageSize = p * s.header.pageSize := by
    rw [← Nat.succ_mul, show (p - 1).succ = p by omega]
  let part : File.View := ⟨⟨s.base⟩, (p - 1) * s.header.pageSize, s.header.pageSize,
    by rw [eq]; exact c.base p lo hi absent⟩
  have sub : (File.View.ofByteArray s.base).sub? part.start part.length = some part := by
    simp [File.View.sub?, part, File.View.ofByteArray, File.View.ofBytes, eq,
      Silmaril.Formats.Bytes.length, c.base p lo hi absent]
  have exactRead := File.View.readExact?_of_sub? _ _ _ _ sub
  have bytes := (Silmaril.PageRead.readExact?_eq_some_iff _ _ _ _).mp exactRead
  have page : Silmaril.PageRead.ofByteArray s.header.pageSize s.base p =
      some part.materialize.toList := by
    apply (Silmaril.PageRead.ofReader_eq_some_iff _ _ _ _).mpr
    refine ⟨pos, lo, bytes.1, ?_⟩
    intro i inside
    have e := bytes.2 i inside
    change s.base[part.start + i]? = _
    change (File.View.ofByteArray s.base).get? (part.start + i) = _ at e
    have covered := c.base p lo hi absent
    have below : part.start + i < s.base.size := by dsimp [part]; omega
    simpa [File.View.get?, File.View.ofByteArray, File.View.ofBytes,
      Silmaril.Formats.Bytes.length, below] using e
  rw [page]
  simp [Snapshot.pageRead, show s.header.pageSize ≠ 0 by omega, c.page?_base lo hi absent,
    part, File.View.materialize, Silmaril.Formats.Bytes.toList, eq]

end Silmaril.Proofs.Formats.Sqlite.Wal.PageRead
