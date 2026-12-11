module
public import Silmaril.Formats.Sqlite.Integrity.WholeImage.Report
public import Silmaril.Formats.Sqlite.Integrity.Report.Thms
public import Silmaril.Formats.Sqlite.Integrity.PointerMap.Thms
import Silmaril.Proofs.Formats.Sqlite.Integrity.WholeImage
import Silmaril.Proofs.Formats.Sqlite.Integrity.WholeImage.Resize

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

theorem read_stop {e : Stop} (h : read file limits = .error e) (p : Profile) (b : Report.Budget)
    (allocation : Option TableOrder.Allocation := none) :
    run schema file p b limits allocation = .error e := by
  unfold run scan
  rw [h]
  rfl

theorem Checked.view_pass {allocation : Option TableOrder.Allocation}
    (c : Checked schema file limits allocation) (p : Profile) (b : Report.Budget) :
    Report.observe p b c.trace = ⟨[], 0⟩ ↔ Logical p schema c.tables :=
  Proofs.Formats.Sqlite.Integrity.WholeImage.view_pass c p b

theorem pass_iff (schema : Report.Schema) (file : Bytes) (limits : BTree.Wire.Tree.Limits)
    (p : Profile) (b : Report.Budget) (allocation : Option TableOrder.Allocation := none) :
    run schema file p b limits allocation = .ok ⟨[], 0⟩ ↔
      ∃ c, scan schema file limits allocation = .ok c ∧ Logical p schema c.tables :=
  Proofs.Formats.Sqlite.Integrity.WholeImage.pass_iff schema file limits p b allocation

/-- Recovery preserves every refusal, including resource exhaustion. -/
theorem recover (schema : Report.Schema) (file : Bytes) (limits : BTree.Wire.Tree.Limits)
    (p : Profile) (b : Report.Budget) (allocation : Option TableOrder.Allocation := none) :
    run schema file p b limits allocation =
      (run schema file .full .unlimited limits allocation).map (fun v => Report.observe p b v.issues) := by
  unfold run
  cases scan schema file limits allocation <;> rfl

theorem recap (schema : Report.Schema) (file : Bytes) (limits : BTree.Wire.Tree.Limits)
    (p : Profile) {m n : Nat} (h : Report.effective m ≤ Report.effective n)
    (allocation : Option TableOrder.Allocation := none) :
    (run schema file p (.limited n) limits allocation).map (Report.View.cap (Report.effective m)) =
      run schema file p (.limited m) limits allocation := by
  unfold run
  cases scan schema file limits allocation <;> simp [Except.map, Report.recap p _ h]

theorem full_implies_quick {allocation : Option TableOrder.Allocation} (b q : Report.Budget)
    (h : run schema file .full b limits allocation = .ok ⟨[], 0⟩) :
    run schema file .quick q limits allocation = .ok ⟨[], 0⟩ := by
  obtain ⟨c, hc, full⟩ := (pass_iff schema file limits .full b allocation).mp h
  exact (pass_iff schema file limits .quick q allocation).mpr ⟨c, hc, full.1⟩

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

/-- The capped request never rebuilds a 64-bucket list, even when the
growth condition is true. -/
theorem resize_capped (alloc : Allocation) (s : Traversal) (h : s.size = 64) :
    resize alloc s = s :=
  Proofs.Formats.Sqlite.Integrity.WholeImage.resize_capped alloc s h

theorem resize_denied (alloc : Allocation) (s : Traversal)
    (h : s.slots.length + 1 ∈ alloc.denied) : resize alloc s = s := by
  simp [resize, h]

/-- This includes the single implicit slot as well as every complete pair. -/
theorem traverse_perm (alloc : Allocation) (ts : List Pair) :
    (traverse alloc ts).slots.Perm (none :: ts.map some) :=
  Proofs.Formats.Sqlite.Integrity.WholeImage.traverse_perm alloc ts

theorem traverse_first (alloc : Allocation) (ts : List Pair)
    (lo : 4 ≤ ts.length) (hi : ts.length ≤ 29) (ok : 5 ∉ alloc.denied) :
    traverse alloc ts = ⟨15, firstResize ts⟩ :=
  Proofs.Formats.Sqlite.Integrity.WholeImage.traverse_first alloc ts lo hi ok

theorem orderFor_small (allocation : Option Allocation)
    (h : (tablesOf (items.map Prod.fst)).length ≤ 3) :
    orderFor allocation items = .ok (pairs items.reverse) := by
  cases allocation <;> simp [orderFor, order, h]

theorem orderFor_agree (alloc : Allocation)
    (hi : (tablesOf (items.map Prod.fst)).length ≤ 29)
    (ok : 5 ∉ alloc.denied) :
    orderFor (some alloc) items = order items :=
  Proofs.Formats.Sqlite.Integrity.WholeImage.orderFor_agree alloc items hi ok

theorem orderFor_perm {allocation : Option Allocation} {ts : List Pair}
    (h : orderFor allocation items = .ok ts) : ts.Perm (pairs items) :=
  Proofs.Formats.Sqlite.Integrity.WholeImage.orderFor_perm h

theorem orderFor_binding {allocation : Option Allocation} {ts : List Pair}
    (h : orderFor allocation items = .ok ts) (t : TableDef) (a : BTree.Wire.Tree.Assembly) :
    (t, a) ∈ ts ↔ ∃ obj, (obj, a) ∈ items ∧ obj.table? = some t := by
  rw [(orderFor_perm h).mem_iff]
  simp [pairs, List.mem_filterMap, Prod.exists, Option.map_eq_some_iff]

/-- Both expanded paths require the same owner and schema limit checks. -/
theorem orderFor_supported {a : Option Allocation} {ts : List Pair}
    (lo : 4 ≤ (tablesOf (items.map Prod.fst)).length)
    (h : orderFor a items = .ok ts) : supported [] items = true :=
  Proofs.Formats.Sqlite.Integrity.WholeImage.orderFor_supported lo h

/-- Once admitted, indexes contribute no slots at any resize. -/
theorem orderFor_iterative (alloc : Allocation)
    (lo : 4 ≤ (tablesOf (items.map Prod.fst)).length) (h : supported [] items = true) :
    orderFor (some alloc) items = .ok ((traverse alloc (pairs items)).slots.filterMap id) := by
  have hn : ¬ (tablesOf (items.map Prod.fst)).length ≤ 3 := by omega
  simp only [orderFor, ite_eq_right hn, ite_eq_left h]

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

/-- Exact agreement including projection failures, on the same interpreted catalog. -/
theorem materialize_agree (alloc : TableOrder.Allocation) {s : Snapshot file limits}
    {items : List (Object × BTree.Wire.Tree.Assembly)}
    (hc : catalogItems schema s.forest.objects = .ok items)
    (hi : (tablesOf (items.map Prod.fst)).length ≤ 29)
    (ok : 5 ∉ alloc.denied) :
    materialize schema s (some alloc) = materialize schema s :=
  Proofs.Formats.Sqlite.Integrity.WholeImage.materialize_agree alloc hc hi ok

theorem materialize_perm {s : Snapshot file limits} {a b : Option TableOrder.Allocation}
    {xs ys : List Report.TableData}
    (hx : materialize schema s a = .ok xs) (hy : materialize schema s b = .ok ys) :
    xs.Perm ys :=
  Proofs.Formats.Sqlite.Integrity.WholeImage.materialize_perm hx hy

/-- Interpretation preserves the entire forest in order, including index assemblies. -/
theorem catalogItems_binding {s : Snapshot file limits}
    {items : List (Object × BTree.Wire.Tree.Assembly)}
    (h : catalogItems schema s.forest.objects = .ok items) :
    items.map (fun p => (some p.1, p.2)) =
      s.forest.objects.map (fun p => (objectOf? schema.interp p.1, p.2.assembly)) :=
  Proofs.Formats.Sqlite.Integrity.WholeImage.catalogItems_binding h

/-- Each scheduled table carries its own claim and the exact ordered index
definitions and claims linked during interpretation of the same catalog. -/
theorem Checked.bindings {a : Option TableOrder.Allocation} (c : Checked schema file limits a) :
    ∃ items ts, catalogItems schema c.snapshot.forest.objects = .ok items ∧
      TableOrder.orderFor a items = .ok ts ∧ ts.Perm (TableOrder.pairs items) ∧
      c.tables.map (fun t => (t.spec, t.claim, t.indexes.map fun i => (i.spec, i.claim))) =
        ts.map (fun pair => (pair.1, pair.2.treeClaim,
          ((IndexOrder.pairs items).foldl (IndexOrder.link pair.1.name) []).map
            fun j => (j.1, j.2.treeClaim))) :=
  Proofs.Formats.Sqlite.Integrity.WholeImage.checked_bindings c

theorem inspect_snapshot {a : Option TableOrder.Allocation} {s : Snapshot file limits}
    {c : Checked schema file limits a} (h : inspect schema s a = .ok c) : c.snapshot = s :=
  Proofs.Formats.Sqlite.Integrity.WholeImage.inspect_snapshot h

/-- Matching the first allocation preserves the exact trace through 29. -/
theorem Checked.trace_agree {alloc : TableOrder.Allocation}
    (c : Checked schema file limits (some alloc)) (d : Checked schema file limits)
    (h : c.snapshot = d.snapshot) {items : List (Object × BTree.Wire.Tree.Assembly)}
    (hc : catalogItems schema c.snapshot.forest.objects = .ok items)
    (hi : (tablesOf (items.map Prod.fst)).length ≤ 29) (ok : 5 ∉ alloc.denied) :
    c.trace = d.trace :=
  Proofs.Formats.Sqlite.Integrity.WholeImage.trace_agree alloc c d h hc hi ok

/-- A completed inspection can be repeated on the same snapshot with
any explicit schedule. Omitting the schedule can still refuse large catalogs. -/
theorem Checked.reschedule {a : Option TableOrder.Allocation} (c : Checked schema file limits a)
    (b : TableOrder.Allocation) : ∃ d, inspect schema c.snapshot (some b) = .ok d :=
  Proofs.Formats.Sqlite.Integrity.WholeImage.reschedule c b

/-- The complete issue multiset per profile is invariant. This does not
assert equality of order, or of the issues visible at a finite limit. -/
theorem Checked.project_perm {a b : Option TableOrder.Allocation}
    (c : Checked schema file limits a) (d : Checked schema file limits b)
    (h : c.snapshot = d.snapshot) (p : Profile) :
    (Report.project p c.trace).Perm (Report.project p d.trace) :=
  Proofs.Formats.Sqlite.Integrity.WholeImage.project_perm c d h p

theorem Checked.same_total {a b : Option TableOrder.Allocation}
    (c : Checked schema file limits a) (d : Checked schema file limits b)
    (h : c.snapshot = d.snapshot) (p : Profile) (m n : Report.Budget) :
    (Report.observe p m c.trace).total = (Report.observe p n d.trace).total := by
  cases m <;> cases n <;> exact (c.project_perm d h p).length_eq

/-- Two completed inspections of one snapshot give the same pass decision
within a profile, even with different allocation histories and budgets. -/
theorem Checked.same_pass {a b : Option TableOrder.Allocation}
    (c : Checked schema file limits a) (d : Checked schema file limits b)
    (h : c.snapshot = d.snapshot) (p : Profile) (m n : Report.Budget) :
    Report.observe p m c.trace = ⟨[], 0⟩ ↔ Report.observe p n d.trace = ⟨[], 0⟩ := by
  rw [c.view_pass, d.view_pass]
  exact logical_perm (materialize_perm (h ▸ c.projected) d.projected) p

end Silmaril.Formats.Sqlite.Integrity.WholeImage
