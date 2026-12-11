module
public import Silmaril.Formats.Sqlite.Integrity.WholeImage.Report
public import Silmaril.Formats.Sqlite.Integrity.Report.Thms
public import Silmaril.Formats.Sqlite.Integrity.PointerMap.Thms
import Silmaril.Proofs.Formats.Sqlite.Integrity.WholeImage

public section
namespace Silmaril.Formats.Sqlite.Integrity.WholeImage

variable {file : Bytes} {limits : BTree.Wire.Tree.Limits} {schema : Report.Schema}

theorem ownership_sound {free : Freelist.Evidence} {trees : List Ownership.TreeClaim}
    {chains : List Ownership.ChainClaim} {edges : PointerMap.Edges}
    (h : checkOwnership free trees chains edges = .ok ()) :
    Ownership.Exact (.ofImage free.image) (free.claimsWith trees chains) ∧
      (free.image.header.autoVacuum = true →
        PointerMap.Agrees free.image (free.claimsWith trees chains) edges) :=
  Proofs.Formats.Sqlite.Integrity.WholeImage.ownership_sound h

theorem ReadTree.claim_root {image : File.Image} (t : ReadTree image limits) :
    t.assembly.treeClaim.root = t.assembly.root :=
  Proofs.Formats.Sqlite.Integrity.WholeImage.claim_root t

theorem root_gt_one {cell : Cell} {n : Nat} (h : rootOf? cell = some n) : 1 < n :=
  Proofs.Formats.Sqlite.Integrity.WholeImage.root_gt_one h

theorem Snapshot.parsed (s : Snapshot file limits) : File.parse? file = some s.free.image :=
  Proofs.Formats.Sqlite.Integrity.WholeImage.parsed s

theorem Snapshot.owned (s : Snapshot file limits) :
    Ownership.Exact (.ofImage s.free.image) s.claims :=
  (ownership_sound s.checked).1

theorem Snapshot.mapped (s : Snapshot file limits) (h : s.free.image.header.autoVacuum = true) :
    PointerMap.Agrees s.free.image s.claims (edgesOf s.forest.trees) :=
  (ownership_sound s.checked).2 h

/-- On an admitted auto-vacuum image every decoded catalog row has a
checked root entry, regardless of its position in the schema. -/
theorem Snapshot.catalog_root_mapped (s : Snapshot file limits) (ha : s.free.image.header.autoVacuum = true)
    {cells : List Cell} (hc : tableCells? s.forest.schema.assembly = some cells)
    {cell : Cell} (hm : cell ∈ cells) :
    ∃ n, rootOf? cell = some n ∧ 1 < n ∧ File.pointerEntry? s.free.image n = some ⟨.root, 0⟩ :=
  Proofs.Formats.Sqlite.Integrity.WholeImage.catalog_root_mapped s ha hc hm

theorem index_projection {a : BTree.Wire.Tree.Assembly} {idx : IndexDef} {data : Report.IndexData}
    (h : indexData? a idx = some data) :
    List.Forall₂ (fun e k => indexKey? idx e = some k) a.entries data.entries :=
  Proofs.Formats.Sqlite.Integrity.WholeImage.index_projection h

theorem index_records {a : BTree.Wire.Tree.Assembly} {idx : IndexDef} {data : Report.IndexData}
    (h : indexData? a idx = some data) : data.entries.length = a.entries.length :=
  (index_projection h).length_eq.symm

theorem read_stop {e : Stop} (h : read file limits = .error e) (p : Profile) (b : Report.Budget) :
    run schema file p b limits = .error e := by
  unfold run scan
  rw [h]
  rfl

theorem Checked.view_pass (c : Checked schema file limits) (p : Profile) (b : Report.Budget) :
    Report.observe p b c.trace = ⟨[], 0⟩ ↔ Logical p schema c.tables :=
  Proofs.Formats.Sqlite.Integrity.WholeImage.view_pass c p b

theorem pass_iff (schema : Report.Schema) (file : Bytes) (limits : BTree.Wire.Tree.Limits)
    (p : Profile) (b : Report.Budget) :
    run schema file p b limits = .ok ⟨[], 0⟩ ↔
      ∃ c, scan schema file limits = .ok c ∧ Logical p schema c.tables :=
  Proofs.Formats.Sqlite.Integrity.WholeImage.pass_iff schema file limits p b

/-- Recovery preserves every refusal, including resource exhaustion. -/
theorem recover (schema : Report.Schema) (file : Bytes) (limits : BTree.Wire.Tree.Limits)
    (p : Profile) (b : Report.Budget) :
    run schema file p b limits =
      (run schema file .full .unlimited limits).map (fun v => Report.observe p b v.issues) := by
  unfold run
  cases scan schema file limits <;> rfl

theorem recap (schema : Report.Schema) (file : Bytes) (limits : BTree.Wire.Tree.Limits)
    (p : Profile) {m n : Nat} (h : Report.effective m ≤ Report.effective n) :
    (run schema file p (.limited n) limits).map (Report.View.cap (Report.effective m)) =
      run schema file p (.limited m) limits := by
  unfold run
  cases scan schema file limits <;> simp [Except.map, Report.recap p _ h]

theorem full_implies_quick (b q : Report.Budget)
    (h : run schema file .full b limits = .ok ⟨[], 0⟩) :
    run schema file .quick q limits = .ok ⟨[], 0⟩ := by
  obtain ⟨c, hc, full⟩ := (pass_iff schema file limits .full b).mp h
  exact (pass_iff schema file limits .quick q).mpr ⟨c, hc, full.1⟩

end Silmaril.Formats.Sqlite.Integrity.WholeImage
