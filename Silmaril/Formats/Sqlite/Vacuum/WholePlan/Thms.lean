module

public import Silmaril.Formats.Sqlite.Vacuum.WholePlan.Defs
public import Silmaril.Formats.Sqlite.Integrity.WholeImage.Thms

public section
namespace Silmaril.Formats.Sqlite.Vacuum.WholePlan

open Integrity hiding SchemaRow Object

/-- The full predicate holds for this exact scan, including its projected
indexes. The candidate's separate transition relates the two projections. -/
theorem Verified.logical {schema : Report.Schema} {file : Bytes} {limits : BTree.Wire.Tree.Limits}
    (v : Verified schema file limits) : WholeImage.Full schema v.checked.tables := by
  obtain ⟨c, hc, valid⟩ := (WholeImage.pass_iff schema file limits .full .unlimited).mp v.full
  have eq := Except.ok.inj (hc.symm.trans v.scanned)
  exact eq ▸ valid

end Silmaril.Formats.Sqlite.Vacuum.WholePlan
