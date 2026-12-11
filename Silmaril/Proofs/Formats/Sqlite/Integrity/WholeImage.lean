module
public import Silmaril.Formats.Sqlite.Integrity.WholeImage.Report
import Batteries.Data.List.Lemmas
import Silmaril.Formats.Sqlite.Integrity.PointerMap.Thms
import Silmaril.Formats.Sqlite.Integrity.Ownership.Thms
import Silmaril.Formats.Sqlite.Integrity.Report.Thms

public section
namespace Silmaril.Proofs.Formats.Sqlite.Integrity.WholeImage
open Silmaril.Formats Silmaril.Formats.Sqlite
open Silmaril.Formats.Sqlite.Integrity Silmaril.Formats.Sqlite.Integrity.WholeImage

variable {file : Bytes} {limits : BTree.Wire.Tree.Limits} {schema : Report.Schema}

theorem ownership_sound {free : Freelist.Evidence} {trees : List Ownership.TreeClaim}
    {chains : List Ownership.ChainClaim} {edges : PointerMap.Edges}
    (h : checkOwnership free trees chains edges = .ok ()) :
    Ownership.Exact (.ofImage free.image) (free.claimsWith trees chains) ∧
      (free.image.header.autoVacuum = true →
        PointerMap.Agrees free.image (free.claimsWith trees chains) edges) := by
  unfold checkOwnership at h
  dsimp only at h
  split at h
  · cases hp : PointerMap.checkClaims free.image (free.claimsWith trees chains) edges with
    | error err => simp [hp, Except.mapError] at h
    | ok u =>
      cases u
      have a := (PointerMap.checkClaims_ok_iff ..).mp hp
      exact ⟨a.exact, fun _ => a⟩
  next ordinary =>
    split at h
    next owned => exact ⟨((Ownership.classify_owned_iff ..).mp owned).2.2, fun v => (ordinary v).elim⟩
    · contradiction

theorem parsed (s : Snapshot file limits) : File.parse? file = some s.free.image := by
  have h := s.admitted
  unfold Freelist.admitBytes at h
  split at h
  next image hr =>
    unfold Freelist.admitImage at h
    split at h
    · rw [← Except.ok.inj h]
      exact hr
    · contradiction
  · contradiction

theorem claim_root {image : File.Image} (t : ReadTree image limits) :
    t.assembly.treeClaim.root = t.assembly.root := by
  have h := t.layout
  simp only [WholeImage.layoutOk, Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.1.1.1

theorem root_gt_one {cell : Cell} {n : Nat} (h : rootOf? cell = some n) :
    1 < n := by
  unfold rootOf? at h
  split at h
  · simp [guard, Option.bind_eq_some_iff] at h
    unfold Int64.toNatClampNeg at h
    omega
  · contradiction

theorem catalog_root_mapped (s : Snapshot file limits) (ha : s.free.image.header.autoVacuum = true)
    {cells : List Cell} (hc : tableCells? s.forest.schema.assembly = some cells)
    {cell : Cell} (hm : cell ∈ cells) :
    ∃ n, rootOf? cell = some n ∧ 1 < n ∧ File.pointerEntry? s.free.image n = some ⟨.root, 0⟩ := by
  rw [Option.some.inj (hc.symm.trans s.forest.complete)] at hm
  obtain ⟨obj, ho, rfl⟩ := List.mem_map.mp hm
  let a := obj.2.assembly
  have hr : rootOf? obj.1 = some a.root := s.forest.roots obj ho
  have hn := root_gt_one hr
  refine ⟨a.root, hr, hn, ?_⟩
  have he : a.treeClaim.root = a.root := claim_root obj.2
  have ht : a ∈ s.forest.trees :=
    List.mem_cons_of_mem _ (List.mem_map.mpr ⟨obj, ho, rfl⟩)
  have hclaim : a.treeClaim ∈ s.claims.trees := List.mem_map.mpr ⟨a, ht, rfl⟩
  have hp : (⟨a.root, ⟨.root, 0⟩⟩ : PointerMap.Expected) ∈
      PointerMap.expected s.claims (edgesOf s.forest.trees) := by
    unfold PointerMap.expected
    apply List.mem_append_left
    apply List.mem_append_right
    exact List.mem_flatMap.mpr ⟨a.treeClaim, hclaim, by simp [PointerMap.treeEntries, he]⟩
  exact ((ownership_sound s.checked).2 ha).entries _ hp (Nat.ne_of_gt hn)

theorem index_projection {a : BTree.Wire.Tree.Assembly} {idx : IndexDef} {data : Report.IndexData}
    (h : indexData? a idx = some data) :
    List.Forall₂ (fun e k => indexKey? idx e = some k) a.entries data.entries := by
  unfold indexData? at h
  split at h
  · contradiction
  split at h
  · contradiction
  next keys hkeys =>
    split at h
    · cases Option.some.inj h
      exact List.mapM_eq_some_iff_forall₂.mp hkeys
    · contradiction

theorem view_pass (c : Checked schema file limits) (p : Profile) (b : Report.Budget) :
    Report.observe p b c.trace = ⟨[], 0⟩ ↔ Logical p schema c.tables := by
  have empty : Report.observe p b c.trace = ⟨[], 0⟩ ↔ Report.project p c.trace = [] := by
    cases b <;> simp [Report.observe, Report.View.cap, Nat.ne_of_gt (Report.effective_pos _)]
  rw [empty]
  cases p with
  | quick => exact c.quick
  | full => exact c.full

theorem pass_iff (schema : Report.Schema) (file : Bytes) (limits : BTree.Wire.Tree.Limits)
    (p : Profile) (b : Report.Budget) :
    run schema file p b limits = .ok ⟨[], 0⟩ ↔
      ∃ c, scan schema file limits = .ok c ∧ Logical p schema c.tables := by
  unfold run
  cases scan schema file limits <;> simp [Except.map, view_pass]

end Silmaril.Proofs.Formats.Sqlite.Integrity.WholeImage
