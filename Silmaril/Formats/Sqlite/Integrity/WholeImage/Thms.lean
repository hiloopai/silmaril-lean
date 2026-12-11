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

namespace TableOrder

variable {items : List (Object × BTree.Wire.Tree.Assembly)}

/-- Exactly the old reverse-then-filter path, with no new restrictions. -/
theorem order_small (h : (tablesOf (items.map Prod.fst)).length ≤ 3) :
    order items = .ok (pairs items.reverse) := by
  simp only [order, ite_eq_left h]

theorem order_large (h : 30 ≤ (tablesOf (items.map Prod.fst)).length) :
    order items = .error (.unsupported "schema hash order") := by
  have hn : ¬ (tablesOf (items.map Prod.fst)).length ≤ 3 := by omega
  simp only [order, ite_eq_right hn, ite_eq_left h]

/-- This branch declines the entire catalog when the profile check fails. -/
theorem order_first (lo : 4 ≤ (tablesOf (items.map Prod.fst)).length)
    (hi : (tablesOf (items.map Prod.fst)).length < 30) :
    order items = if supported [] items then .ok ((firstResize (pairs items)).filterMap id)
      else .error (.unsupported "schema hash profile") := by
  have hn : ¬ (tablesOf (items.map Prod.fst)).length ≤ 3 := by omega
  simp only [order, ite_eq_right hn, ite_eq_right (Nat.not_le.mpr hi)]

/-- Multiplicities and the association with the complete assembly are preserved. -/
theorem order_perm {ts : List Pair} (h : order items = .ok ts) : ts.Perm (pairs items) :=
  Proofs.Formats.Sqlite.Integrity.WholeImage.order_perm h

/-- Every table still names the assembly of the same interpreted catalog object. -/
theorem order_binding {ts : List Pair} (h : order items = .ok ts)
    (t : TableDef) (a : BTree.Wire.Tree.Assembly) :
    (t, a) ∈ ts ↔ ∃ obj, (obj, a) ∈ items ∧ obj.table? = some t := by
  rw [(order_perm h).mem_iff]
  simp [pairs, List.mem_filterMap, Prod.exists, Option.map_eq_some_iff]

/-- Fix the index list and per-table projection. A successful traversal
materializes the same complete table data as catalog order, up to permutation. -/
theorem order_mapM {ts : List Pair} (h : order items = .ok ts)
    (f : Pair → Except Stop Report.TableData) {vs : List Report.TableData}
    (hv : ts.mapM f = .ok vs) :
    ∃ ws, (pairs items).mapM f = .ok ws ∧ vs.Perm ws :=
  Proofs.Formats.Sqlite.Integrity.WholeImage.order_mapM h f hv

/-- In the expanded branch, indexes affect admission but do not
contribute slots or change the traversal of the same table pairs. -/
theorem order_expanded {ts : List Pair} (lo : 4 ≤ (tablesOf (items.map Prod.fst)).length)
    (h : order items = .ok ts) :
    supported [] items = true ∧ ts = (firstResize (pairs items)).filterMap id :=
  Proofs.Formats.Sqlite.Integrity.WholeImage.order_expanded lo h

/-- The expanded profile requires exact binding to an earlier owner. -/
theorem supported_index {o : Object} {a : BTree.Wire.Tree.Assembly} {i : IndexDef}
    (hi : o.definition = .index i) (left right : List (Object × BTree.Wire.Tree.Assembly))
    (h : supported [] (left ++ (o, a) :: right) = true) :
    o.row.name = i.name ∧ o.row.tableName = i.table ∧ o.row.rootPage = a.root ∧
      ∃ t ∈ pairs left, t.1.name = i.table :=
  Proofs.Formats.Sqlite.Integrity.WholeImage.supported_index hi left right h

theorem supported_limit (h : supported [] items = true) : items.length + 1 ≤ 10000000 := by
  simp only [supported, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1

end TableOrder

namespace IndexOrder

variable (owner : String) (items : List (Object × BTree.Wire.Tree.Assembly))

/-- Executable traversal equals successive per-owner prepends during
catalog loading, regardless of interleaving with other owners. -/
theorem select_links :
    select owner (pairs items.reverse) = (pairs items).foldl (link owner) [] :=
  Proofs.Formats.Sqlite.Integrity.WholeImage.IndexOrder.select_links owner items

theorem select_reverse :
    select owner (pairs items.reverse) = (select owner (pairs items)).reverse :=
  Proofs.Formats.Sqlite.Integrity.WholeImage.IndexOrder.select_reverse owner items

theorem select_perm :
    (select owner (pairs items.reverse)).Perm (select owner (pairs items)) := by
  rw [select_reverse]
  exact List.reverse_perm _

theorem select_binding (i : IndexDef) (a : BTree.Wire.Tree.Assembly) :
    (i, a) ∈ select owner (pairs items.reverse) ↔
      (∃ o, (o, a) ∈ items ∧ o.index? = some i) ∧ SameName owner i.table := by
  simp [select, pairs, List.mem_filterMap, Prod.exists, Option.map_eq_some_iff]

theorem select_mapM (f : Pair → Except Stop Report.IndexData)
    {vs : List Report.IndexData} (hv : (select owner (pairs items.reverse)).mapM f = .ok vs) :
    ∃ ws, (select owner (pairs items)).mapM f = .ok ws ∧ vs.Perm ws :=
  Proofs.Formats.Sqlite.Integrity.WholeImage.IndexOrder.select_mapM owner items f hv

end IndexOrder

theorem index_binding {a : BTree.Wire.Tree.Assembly} {idx : IndexDef} {data : Report.IndexData}
    (h : indexData? a idx = some data) : data.spec = idx ∧ data.claim = a.treeClaim :=
  Proofs.Formats.Sqlite.Integrity.WholeImage.index_binding h

/-- Only the index list of the indicated table varies. Both logical
predicates are insensitive to the permutation of complete index data. -/
theorem logical_indexes (before after : List Report.TableData) (t : Report.TableData)
    {is : List Report.IndexData} (h : t.indexes.Perm is) (p : Profile) :
    Logical p schema (before ++ t :: after) ↔
      Logical p schema (before ++ {t with indexes := is} :: after) := by
  cases p <;> simp only [Logical, Quick, Full, List.forall_mem_append, List.forall_mem_cons,
    Corresponds, h.mem_iff]

/-- Permuting complete table data preserves both predicates. Diagnostic
order and the visible messages under a cap can change. -/
theorem logical_perm {xs ys : List Report.TableData} (h : xs.Perm ys) (p : Profile) :
    Logical p schema xs ↔ Logical p schema ys := by
  cases p <;> simp only [Logical, Full, Quick, h.mem_iff]

theorem issues_phases {ts : List Report.TableData} {trace : List Report.Issue}
    (h : issues schema ts = .ok trace) :
    ∃ groups, ts.mapM (Report.rowIssues schema) = .ok groups ∧
      trace = ts.flatMap Report.countIssues ++ groups.flatten :=
  Proofs.Formats.Sqlite.Integrity.WholeImage.issues_phases h

end Silmaril.Formats.Sqlite.Integrity.WholeImage
