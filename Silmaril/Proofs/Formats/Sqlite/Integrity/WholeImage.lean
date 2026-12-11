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

theorem view_pass {allocation : Option TableOrder.Allocation}
    (c : Checked schema file limits allocation) (p : Profile) (b : Report.Budget) :
    Report.observe p b c.trace = ⟨[], 0⟩ ↔ Logical p schema c.tables := by
  have empty : Report.observe p b c.trace = ⟨[], 0⟩ ↔ Report.project p c.trace = [] := by
    cases b <;> simp [Report.observe, Report.View.cap, Nat.ne_of_gt (Report.effective_pos _)]
  rw [empty]
  cases p with
  | quick => exact c.quick
  | full => exact c.full

theorem pass_iff (schema : Report.Schema) (file : Bytes) (limits : BTree.Wire.Tree.Limits)
    (p : Profile) (b : Report.Budget) (allocation : Option TableOrder.Allocation := none) :
    run schema file p b limits allocation = .ok ⟨[], 0⟩ ↔
      ∃ c, scan schema file limits allocation = .ok c ∧ Logical p schema c.tables := by
  unfold run
  cases scan schema file limits allocation <;> simp [Except.map, view_pass]

open BTree.Wire.Tree (Assembly)
open WholeImage.TableOrder

theorem insert_perm (size : Nat) (xs : List (Option Pair)) (x : Option Pair) :
    (insertAt size xs x).Perm (x :: xs) := by
  unfold insertAt
  dsimp only
  exact List.perm_middle.trans (by rw [List.take_append_drop])

theorem fold_perm (size : Nat) (xs acc : List (Option Pair)) :
    (xs.foldl (insertAt size) acc).Perm (acc ++ xs) := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons]
    exact (ih _).trans (((insert_perm size acc x).append_right xs).trans List.perm_middle.symm)

private theorem resize_perm (ts : List Pair) :
    ((firstResize ts).filterMap id).Perm ts := by
  have h := (fold_perm 15 ((ts.take 3).reverse.map some ++ [none] ++ (ts.drop 3).map some) []).filterMap id
  change ((firstResize ts).filterMap id).Perm _ at h
  simp only [List.nil_append, List.filterMap_append, List.filterMap_map, Function.comp_def,
    List.filterMap_some, List.filterMap_cons, List.filterMap_nil, id_eq, List.append_nil] at h
  have rev := (List.reverse_perm (ts.take 3)).append_right (ts.drop 3)
  rw [List.take_append_drop] at rev
  exact h.trans rev

theorem order_perm {items : List (Object × Assembly)} {ts : List Pair}
    (h : order items = .ok ts) : ts.Perm (pairs items) := by
  unfold order at h
  dsimp only at h
  split at h
  · cases Except.ok.inj h
    unfold pairs
    rw [List.filterMap_reverse]
    exact List.reverse_perm _
  split at h
  · contradiction
  split at h
  · cases Except.ok.inj h
    exact resize_perm _
  · contradiction

theorem issues_phases {ts : List Report.TableData} {trace : List Report.Issue}
    (h : issues schema ts = .ok trace) :
    ∃ groups, ts.mapM (Report.rowIssues schema) = .ok groups ∧
      trace = ts.flatMap Report.countIssues ++ groups.flatten := by
  unfold issues at h
  cases hg : ts.mapM (Report.rowIssues schema) with
  | error e => rw [hg] at h; contradiction
  | ok gs =>
    rw [hg] at h
    exact ⟨gs, rfl, (Except.ok.inj h).symm⟩

theorem mapM_perm {α β ε : Type} (f : α → Except ε β) {xs ys : List α}
    (hp : xs.Perm ys) {vs : List β} (h : xs.mapM f = .ok vs) :
    ∃ ws, ys.mapM f = .ok ws ∧ vs.Perm ws := by
  induction hp generalizing vs with
  | nil => exact ⟨vs, h, .refl _⟩
  | @cons x xs ys hp ih =>
    rw [List.mapM_cons] at h
    cases hx : f x <;> cases ht : xs.mapM f <;>
      simp [pure, Except.pure, bind, Except.bind, hx, ht] at h
    next y tail =>
      obtain ⟨ws, hw, perm⟩ := ih ht
      subst vs
      exact ⟨y :: ws, by rw [List.mapM_cons, hx, hw]; rfl, perm.cons y⟩
  | swap x y xs =>
    simp only [List.mapM_cons] at h
    cases hx : f x <;> cases hy : f y <;> cases ht : xs.mapM f <;>
      simp [pure, Except.pure, bind, Except.bind, hx, hy, ht] at h
    next a b tail =>
      subst vs
      exact ⟨a :: b :: tail, by rw [List.mapM_cons, List.mapM_cons, hx, hy, ht]; rfl, .swap ..⟩
  | trans _ _ ih ih' =>
    obtain ⟨us, hu, p⟩ := ih h
    obtain ⟨ws, hw, q⟩ := ih' hu
    exact ⟨ws, hw, p.trans q⟩

theorem order_mapM {items : List (Object × Assembly)} {ts : List Pair}
    (h : order items = .ok ts) (f : Pair → Except Stop Report.TableData)
    {vs : List Report.TableData} (hv : ts.mapM f = .ok vs) :
    ∃ ws, (pairs items).mapM f = .ok ws ∧ vs.Perm ws :=
  mapM_perm f (order_perm h) hv

namespace IndexOrder

open Silmaril.Formats.Sqlite.Integrity.WholeImage.IndexOrder (select link)
variable (owner : String) (items : List (Object × Assembly))

theorem select_reverse :
    select owner (IndexOrder.pairs items.reverse) = (select owner (IndexOrder.pairs items)).reverse := by
  simp [select, IndexOrder.pairs, List.filterMap_reverse, List.filter_reverse]

private theorem fold_link (xs acc : List IndexOrder.Pair) :
    xs.foldl (link owner) acc = (select owner xs).reverse ++ acc := by
  induction xs generalizing acc with
  | nil => rfl
  | cons i xs ih =>
    rw [List.foldl_cons, ih]
    by_cases h : SameName owner i.1.table <;> simp [select, link, h]

theorem select_links :
    select owner (IndexOrder.pairs items.reverse) = (IndexOrder.pairs items).foldl (link owner) [] := by
  rw [select_reverse, fold_link, List.append_nil]

theorem select_mapM (f : IndexOrder.Pair → Except Stop Report.IndexData)
    {vs : List Report.IndexData} (hv : (select owner (IndexOrder.pairs items.reverse)).mapM f = .ok vs) :
    ∃ ws, (select owner (IndexOrder.pairs items)).mapM f = .ok ws ∧ vs.Perm ws := by
  rw [select_reverse] at hv
  exact mapM_perm f (List.reverse_perm _) hv

end IndexOrder

theorem index_binding {a : Assembly} {idx : IndexDef} {data : Report.IndexData}
    (h : indexData? a idx = some data) : data.spec = idx ∧ data.claim = a.treeClaim := by
  unfold indexData? at h
  split at h
  · contradiction
  split at h
  · contradiction
  split at h
  · cases Option.some.inj h
    exact ⟨rfl, rfl⟩
  · contradiction

theorem order_expanded {items : List (Object × Assembly)} {ts : List Pair}
    (lo : 4 ≤ (tablesOf (items.map Prod.fst)).length)
    (h : order items = .ok ts) :
    supported [] items = true ∧ ts = (firstResize (pairs items)).filterMap id := by
  unfold order at h
  dsimp only at h
  split at h
  · omega
  split at h
  · contradiction
  split at h
  · exact ⟨by assumption, (Except.ok.inj h).symm⟩
  · contradiction

private theorem owners_index {o : Object} {a : Assembly} {i : IndexDef}
    (hi : o.definition = .index i) (left right : List (Object × Assembly)) (seen : List String)
    (h : owners seen (left ++ (o, a) :: right) = true) :
    o.row.name = i.name ∧ o.row.tableName = i.table ∧ o.row.rootPage = a.root ∧
      (i.table ∈ seen ∨ ∃ t ∈ TableOrder.pairs left, t.1.name = i.table) := by
  induction left generalizing seen with
  | nil =>
    simp only [List.nil_append, owners, hi, Bool.and_eq_true, beq_iff_eq,
      List.contains_iff_mem] at h
    exact ⟨h.1.1.1.1.1.2, h.1.1.1.1.2, h.1.1.2, .inl h.2.1⟩
  | cons first rest ih =>
    rcases first with ⟨obj, tree⟩
    cases hd : obj.definition with
    | index j =>
      simp only [List.cons_append, owners, hd, Bool.and_eq_true] at h
      simpa only [TableOrder.pairs, List.filterMap_cons, Object.table?, hd, Option.map_none]
        using ih _ h.2.2
    | table t =>
      simp only [List.cons_append, owners, hd, Bool.and_eq_true] at h
      obtain ⟨hn, ho, hr, hm⟩ := ih _ h.2
      refine ⟨hn, ho, hr, ?_⟩
      simp only [TableOrder.pairs, List.filterMap_cons, Object.table?, hd, Option.map_some]
      rcases hm with hm | ⟨pair, hh, he⟩
      · rcases List.mem_cons.mp hm with he | hb
        · exact .inr ⟨(t, tree), .head _, he.symm⟩
        · exact .inl hb
      · exact .inr ⟨pair, .tail _ hh, he⟩

theorem supported_index {o : Object} {a : Assembly} {i : IndexDef}
    (hi : o.definition = .index i) (left right : List (Object × Assembly))
    (h : supported [] (left ++ (o, a) :: right) = true) :
    o.row.name = i.name ∧ o.row.tableName = i.table ∧ o.row.rootPage = a.root ∧
      ∃ t ∈ TableOrder.pairs left, t.1.name = i.table := by
  simp only [supported, Bool.and_eq_true] at h
  simpa using owners_index hi left right [] h.2

end Silmaril.Proofs.Formats.Sqlite.Integrity.WholeImage
