module
public import Silmaril.Formats.Sqlite.Integrity.Resolved.Unique.Paired.Defs
public import Silmaril.Formats.Sqlite.Integrity.Resolved.Unique.Thms
import Silmaril.Proofs.Formats.Sqlite.Integrity.Resolved.Unique.Paired

public section
namespace Silmaril.Formats.Sqlite.Integrity.Resolved.Unique.Paired

variable {file : Bytes} {limits : BTree.Wire.Tree.Limits} {s : WholeImage.Snapshot file limits}
  {o : Schema.IndexMetadata.Observation} (b : Binding s (some o))

theorem explicit_binding : b.extra.explicit? = some (explicit b.extra) :=
  (Option.some_get _).symm

/-- After the owner creates the implicit link, the original catalog has
exactly one root assignment and one prepend, in either order. -/
theorem load_order :
    ∃ e : Slot s, b.slots.extra = some e ∧ (explicit b.extra).2 = e.2.assembly ∧
      (s.forest.objects = [b.slots.owner, b.slots.auto, e] ∨
       s.forest.objects = [b.slots.owner, e, b.slots.auto]) ∧
      s.forest.objects.tail.foldl (fun prior x =>
        if x.1.record[4]? = some .null then prior
        else WholeImage.IndexOrder.link (owner b).1.name prior (explicit b.extra))
          [b.automatic] = schedule b :=
  Proofs.Formats.Sqlite.Integrity.Resolved.Unique.Paired.load_order b

/-- Both complete pairs survive per-owner selection, explicit first. -/
theorem selected :
    schedule b = [explicit b.extra, b.automatic] ∧
      WholeImage.IndexOrder.select (owner b).1.name (schedule b) = schedule b :=
  Proofs.Formats.Sqlite.Integrity.Resolved.Unique.Paired.selected b

/-- Position-by-position index decoding. WholeImage.index_binding gives
each descriptor and tree claim, and index_projection gives every key. -/
theorem projection (c : Checked b) :
    c.table.spec = (owner b).1 ∧ c.table.claim = (owner b).2.treeClaim ∧
      (∃ cells, WholeImage.tableCells? (owner b).2 = some cells ∧
        c.table.rows = cells.map (owner b).1.row) ∧
      List.Forall₂ (fun x v => WholeImage.indexData? x.2 x.1 = some v)
        [explicit b.extra, b.automatic] c.table.indexes :=
  Proofs.Formats.Sqlite.Integrity.Resolved.Unique.Paired.projection b c

/-- Every count discrepancy precedes the row diagnostics. -/
theorem phases (c : Checked b) :
    ∃ rows, Report.rowIssues (rowSchema b) c.table = .ok rows ∧
      c.trace = Report.countIssues c.table ++ rows :=
  Proofs.Formats.Sqlite.Integrity.Resolved.Unique.Paired.phases b c

/-- If the same declaration and complete pairs are rebound, the physical
catalog placement cannot change a completed report. -/
theorem same_trace {other : Bytes} {bounds : BTree.Wire.Tree.Limits}
    {s' : WholeImage.Snapshot other bounds} {o' : Schema.IndexMetadata.Observation}
    (b' : Binding s' (some o')) (c : Checked b) (c' : Checked b')
    (hd : b.decl = b'.decl) (ht : owner b = owner b')
    (he : explicit b.extra = explicit b'.extra) (ha : b.automatic = b'.automatic) :
    c.trace = c'.trace :=
  Proofs.Formats.Sqlite.Integrity.Resolved.Unique.Paired.same_trace b b' c c' hd ht he ha

theorem row_rules (r : Row) :
    (rowSchema b).columnNames (owner b).1 = b.decl.base.cols.map File.LeafCatalog.Column.name ∧
      (rowSchema b).constraints (owner b).1 r = if fits b.decl.base.cols r then some true else none := by
  simp [rowSchema, schemaOf, owner, columns?, Entry.table?, guard, Option.bind]
  cases fits b.decl.base.cols r <;> rfl

theorem view_pass (c : Checked b) (p : Profile) (n : Report.Budget) :
    Report.observe p n c.trace = ⟨[], 0⟩ ↔ WholeImage.Logical p (rowSchema b) [c.table] :=
  Proofs.Formats.Sqlite.Integrity.Resolved.Unique.Paired.view_pass b c p n

theorem pass_iff (p : Profile) (n : Report.Budget) :
    run b p n = .ok ⟨[], 0⟩ ↔
      ∃ c, inspect b = .ok c ∧ WholeImage.Logical p (rowSchema b) [c.table] :=
  Proofs.Formats.Sqlite.Integrity.Resolved.Unique.Paired.pass_iff b p n

theorem producer_stop {t : Report.TableData} {e : WholeImage.Stop}
    (hp : WholeImage.projectTable (schedule b) (owner b) = .ok t)
    (hi : WholeImage.issues (rowSchema b) [t] = .error e) : inspect b = .error e :=
  Proofs.Formats.Sqlite.Integrity.Resolved.Unique.Paired.producer_stop b hp hi

theorem projection_stop {e : WholeImage.Stop}
    (h : WholeImage.projectTable (schedule b) (owner b) = .error e) : inspect b = .error e := by
  unfold inspect
  split <;> grind

theorem stop {e : WholeImage.Stop} (h : inspect b = .error e) (p : Profile) (n : Report.Budget) :
    run b p n = .error e := by simp [run, h, Except.map]

theorem full_implies_quick (m n : Report.Budget) (h : run b .full m = .ok ⟨[], 0⟩) :
    run b .quick n = .ok ⟨[], 0⟩ := by
  obtain ⟨c, hc, full⟩ := (pass_iff b .full m).mp h
  exact (pass_iff b .quick n).mpr ⟨c, hc, full.1⟩

/-- Project first, then cap. Errors are preserved unchanged. -/
theorem recover (p : Profile) (n : Report.Budget) :
    run b p n = (run b .full .unlimited).map (fun v => Report.observe p n v.issues) := by
  unfold run
  cases inspect b <;> rfl

theorem recap (p : Profile) {m n : Nat} (h : Report.effective m ≤ Report.effective n) :
    (run b p (.limited n)).map (Report.View.cap (Report.effective m)) = run b p (.limited m) := by
  unfold run
  cases inspect b <;> simp [Except.map, Report.recap p _ h]

/-- Within either profile, the unlimited report determines every prefix
and preserves the exact total. -/
theorem unlimited_refines (c : Checked b) (p : Profile) (n : Nat) :
    (Report.observe p .unlimited c.trace).Refines (Report.observe p (.limited n) c.trace) :=
  Report.unlimited_refines p c.trace n

end Silmaril.Formats.Sqlite.Integrity.Resolved.Unique.Paired
