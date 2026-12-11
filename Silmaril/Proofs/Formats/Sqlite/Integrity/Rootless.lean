module
public import Silmaril.Formats.Sqlite.Integrity.Rootless.Reference
import Silmaril.Formats.Sqlite.Integrity.WholeImage.Thms

public section
namespace Silmaril.Proofs.Formats.Sqlite.Integrity.Rootless

open Silmaril.Formats Silmaril.Formats.Sqlite Silmaril.Formats.Sqlite.Integrity
open Silmaril.Formats.Sqlite.Integrity.Rootless
open WholeImage (rootOf? ReadTree)

variable {file : Bytes} {limits : BTree.Wire.Tree.Limits} {schema : Schema}

private theorem filter_roots (cells : List Cell) :
    (rooted cells).filterMap rootOf? = cells.filterMap rootOf? := by
  unfold rooted
  induction cells with
  | nil => rfl
  | cons c cs ih => cases h : rootOf? c <;> simp [h, ih]

private theorem object_roots {image : File.Image} (xs : List (Cell × ReadTree image limits))
    (h : ∀ obj ∈ xs, rootOf? obj.1 = some obj.2.assembly.root) :
    xs.map (·.2.assembly.treeClaim.root) = (xs.map Prod.fst).filterMap rootOf? := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have ht := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    simp only [List.map_cons, List.filterMap_cons, h x (by simp), x.2.claim_root, ht]

theorem claim_roots (s : Source file limits) :
    s.claims.trees.map (·.root) = 1 :: s.cells.filterMap rootOf? := by
  rw [← filter_roots, ← s.retained, ← object_roots s.objects s.roots]
  simp [Source.claims, Freelist.Evidence.claimsWith, Source.trees, Function.comp_def,
    s.schema.claim_root, s.schemaRoot]

theorem omitted (s : Source file limits) {c : Cell} (hm : c ∈ s.cells) (hn : rootOf? c = none) :
    ∃ r, SchemaRow.ofRecord? c.record = some r ∧ r.rootPage = 0 ∧
      (r.type = "view" ∨ r.type = "trigger") := by
  have h := s.recognized c hm
  simp [hn, Option.isSome_iff_exists, declaration?, guard, Option.bind_eq_some_iff] at h
  grind

theorem catalog_root_mapped (c : Checked schema file limits)
    (ha : c.source.free.image.header.autoVacuum = true) {n : Nat}
    (hm : n ∈ c.source.cells.filterMap rootOf?) :
    File.pointerEntry? c.source.free.image n = some ⟨.root, 0⟩ := by
  obtain ⟨cell, _, hr⟩ := List.mem_filterMap.mp hm
  have hn := (WholeImage.root_gt_one hr).ne'
  let s := c.source
  have ht : n ∈ s.claims.trees.map (·.root) := by
    rw [claim_roots]
    exact List.mem_cons_of_mem _ hm
  obtain ⟨tr, ht, he⟩ := List.mem_map.mp ht
  have hp : (⟨n, ⟨.root, 0⟩⟩ : PointerMap.Expected) ∈
      PointerMap.expected s.claims (WholeImage.edgesOf s.trees) := by
    unfold PointerMap.expected
    apply List.mem_append_left
    apply List.mem_append_right
    exact List.mem_flatMap.mpr ⟨tr, ht, by simp [PointerMap.treeEntries, he]⟩
  exact ((WholeImage.ownership_sound c.owned).2 ha).entries _ hp hn

theorem pass_iff (schema : Schema) (file : Bytes) (limits : BTree.Wire.Tree.Limits)
    (p : Profile) (b : Report.Budget) :
    run schema file p b limits = .ok ⟨[], 0⟩ ↔ ∃ c, scan schema file limits = .ok c ∧
      WholeImage.Logical p schema.stored c.logical.tables := by
  have view (c : Checked schema file limits) :
      Report.observe p b c.logical.trace = ⟨[], 0⟩ ↔
        WholeImage.Logical p schema.stored c.logical.tables := by
    have empty : Report.observe p b c.logical.trace = ⟨[], 0⟩ ↔
        Report.project p c.logical.trace = [] := by
      cases b <;> simp [Report.observe, Report.View.cap, Nat.ne_of_gt (Report.effective_pos _)]
    rw [empty]
    cases p with
    | quick => exact c.logical.quick
    | full => exact c.logical.full
  unfold run
  cases scan schema file limits <;> simp [Except.map, view]

end Silmaril.Proofs.Formats.Sqlite.Integrity.Rootless
