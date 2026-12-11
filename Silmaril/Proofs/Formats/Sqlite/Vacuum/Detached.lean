module

public import Silmaril.Formats.Sqlite.Vacuum.Detached.Defs

public section
namespace Silmaril.Proofs.Formats.Sqlite.Vacuum.Detached

open Silmaril.Formats Silmaril.Formats.Sqlite Vacuum

theorem sameFrame {source : Bytes} {limits : BTree.Wire.Tree.Limits} {req : Detached.Request}
    (d : Detached.Candidate source limits req) (i : Resize.Candidate source limits req.options none) :
    ∃ mapped, d.bytes = stampHeader 1 (some Detached.writerVersion) mapped ∧
      i.bytes = InPlace.advanceCounter i.before.db.image.header.changeCounter mapped := by
  have input := Except.ok.inj (d.verified.symm.trans i.verified)
  obtain ⟨f, m, hf, hm, hd⟩ := d.generated
  obtain ⟨g, n, hg, hn, hi⟩ := i.generated
  rw [input] at hf
  rw [Except.ok.inj (hf.symm.trans hg)] at hm
  rw [Except.ok.inj (hm.symm.trans hn)] at hd
  exact ⟨n, hd, hi⟩

end Silmaril.Proofs.Formats.Sqlite.Vacuum.Detached
