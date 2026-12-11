module
public import Silmaril.Formats.Sqlite.Integrity.WholeImage.Report
import Silmaril.Proofs.Formats.Sqlite.Integrity.WholeImage

public section
namespace Silmaril.Proofs.Formats.Sqlite.Integrity.WholeImage
open Silmaril.Formats Silmaril.Formats.Sqlite
open Silmaril.Formats.Sqlite.Integrity Silmaril.Formats.Sqlite.Integrity.WholeImage
open TableOrder
open BTree.Wire.Tree (Assembly)

variable (alloc : TableOrder.Allocation)

theorem resize_capped (s : Traversal) (h : s.size = 64) : resize alloc s = s := by
  have hr : request s.size (s.slots.length + 1) = s.size := by
    simp only [request, h]
    split <;> omega
  simp [resize, hr]

private theorem resize_perm_slots (s : Traversal) : (resize alloc s).slots.Perm s.slots := by
  unfold resize
  dsimp only
  split
  · exact .refl _
  · exact fold_perm _ _ []

private theorem step_perm (s : Traversal) (x : Option Pair) :
    (advance alloc s x).slots.Perm (x :: s.slots) := by
  unfold advance
  dsimp only
  have h := (resize_perm_slots alloc s).cons x
  split
  · exact h
  · exact (insert_perm ..).trans h

private theorem steps_perm (xs : List (Option Pair)) (s : Traversal) :
    (xs.foldl (advance alloc) s).slots.Perm (s.slots ++ xs) := by
  induction xs generalizing s with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons]
    exact (ih _).trans (((step_perm alloc s x).append_right xs).trans List.perm_middle.symm)

theorem traverse_perm (ts : List Pair) :
    (traverse alloc ts).slots.Perm (none :: ts.map some) := by
  unfold traverse
  have old := (List.reverse_perm (ts.take 3)).map some
  apply (steps_perm ..).trans
  simp only [List.append_assoc, List.singleton_append]
  apply List.perm_middle.trans
  apply List.Perm.cons
  simpa only [← List.map_append, List.take_append_drop] using old.append_right ((ts.drop 3).map some)

theorem orderFor_perm {allocation : Option Allocation} {items : List (Object × Assembly)}
    {ts : List Pair} (h : orderFor allocation items = .ok ts) : ts.Perm (pairs items) := by
  cases allocation with
  | none => exact order_perm h
  | some a =>
    simp only [orderFor] at h
    split at h
    · cases Except.ok.inj h
      unfold pairs
      rw [List.filterMap_reverse]
      exact List.reverse_perm _
    split at h
    · cases Except.ok.inj h
      simpa only [List.filterMap_cons, List.filterMap_map, Function.comp_def, List.filterMap_some,
        id_eq] using (traverse_perm a (pairs items)).filterMap id
    · split at h <;> contradiction

private theorem steady (xs ys : List (Option Pair)) (h : ys.length + xs.length ≤ 30) :
    xs.foldl (advance alloc) ⟨15, ys⟩ = ⟨15, xs.foldl TableOrder.insert ys⟩ := by
  induction xs generalizing ys with
  | nil => rfl
  | cons x xs ih =>
    have hr : request 15 (ys.length + 1) = 15 := by
      simp only [request, List.length_cons] at *
      split <;> omega
    have hs : advance alloc ⟨15, ys⟩ x = ⟨15, TableOrder.insert ys x⟩ := by
      simp [advance, resize, hr, TableOrder.insert]
    rw [List.foldl_cons, List.foldl_cons, hs, ih]
    have he := (insert_perm 15 ys x).length_eq
    simp only [TableOrder.insert, List.length_cons] at *
    omega

theorem traverse_first (ts : List Pair) (lo : 4 ≤ ts.length) (hi : ts.length ≤ 29)
    (ok : 5 ∉ alloc.denied) :
    traverse alloc ts = ⟨15, firstResize ts⟩ := by
  let old := (ts.take 3).reverse.map some ++ [none]
  have hl : old.length = 4 := by simp [old]; omega
  let rest := (ts.drop 3).map some
  have ht : rest.length = ts.length - 3 := by simp [rest]
  change rest.foldl (advance alloc) ⟨0, old⟩ = ⟨15, (old ++ rest).foldl TableOrder.insert []⟩
  rw [List.foldl_append]
  cases he : rest with
  | nil => simp [he] at ht; omega
  | cons x xs =>
    have hs : advance alloc ⟨0, old⟩ x =
        ⟨15, TableOrder.insert (old.foldl TableOrder.insert []) x⟩ := by
      simp [advance, resize, hl, request, ok, TableOrder.insert]
    rw [List.foldl_cons, List.foldl_cons, hs, steady]
    have hh := (fold_perm 15 old []).length_eq
    have hx := (insert_perm 15 (old.foldl (insertAt 15) []) x).length_eq
    simp only [TableOrder.insert, List.nil_append, List.length_cons, he] at *
    omega

private theorem pairs_count (items : List (Object × Assembly)) :
    (pairs items).length = (tablesOf (items.map Prod.fst)).length := by
  induction items with
  | nil => rfl
  | cons p ps ih =>
    rcases p with ⟨o, a⟩
    cases h : o.table? <;> simp [pairs, tablesOf, h] at * <;> assumption

theorem orderFor_agree (items : List (Object × Assembly))
    (hi : (tablesOf (items.map Prod.fst)).length ≤ 29)
    (ok : 5 ∉ alloc.denied) :
    orderFor (some alloc) items = order items := by
  unfold orderFor order
  dsimp only
  split
  · rfl
  next hn =>
    have he := pairs_count items
    rw [traverse_first alloc _ (by omega) (by omega) ok]
    have near : ¬30 ≤ (tablesOf (items.map Prod.fst)).length := by omega
    simp [near]

variable {file : Bytes} {limits : BTree.Wire.Tree.Limits} {schema : Report.Schema}
variable {s : Snapshot file limits}

theorem materialize_agree {items : List (Object × Assembly)}
    (hc : catalogItems schema s.forest.objects = .ok items)
    (hi : (tablesOf (items.map Prod.fst)).length ≤ 29)
    (ok : 5 ∉ alloc.denied) :
    materialize schema s (some alloc) = materialize schema s := by
  simp only [materialize, materializeObjects, hc, bind, Except.bind]
  rw [orderFor_agree alloc items hi ok]
  rfl

theorem materialize_perm {a b : Option Allocation} {xs ys : List Report.TableData}
    (hx : materialize schema s a = .ok xs) (hy : materialize schema s b = .ok ys) :
    xs.Perm ys := by
  unfold materialize materializeObjects at hx hy
  cases hc : catalogItems schema s.forest.objects with
  | error e => rw [hc] at hx; contradiction
  | ok items =>
    simp only [hc, bind, Except.bind] at hx hy
    cases ha : orderFor a items with
    | error e => rw [ha] at hx; contradiction
    | ok ts =>
      cases hb : orderFor b items with
      | error e => rw [hb] at hy; contradiction
      | ok us =>
        simp only [ha] at hx
        simp only [hb] at hy
        have p := (orderFor_perm ha).trans (orderFor_perm hb).symm
        obtain ⟨zs, hz, hp⟩ := mapM_perm _ p hx
        exact Except.ok.inj (hz.symm.trans hy) ▸ hp

private theorem issues_transport {xs ys : List Report.TableData} {trace : List Report.Issue}
    (hp : xs.Perm ys) (h : issues schema xs = .ok trace) :
    ∃ us, issues schema ys = .ok us ∧ trace.Perm us := by
  obtain ⟨gs, hg, ht⟩ := issues_phases h
  obtain ⟨vs, hv, perm⟩ := mapM_perm _ hp hg
  refine ⟨ys.flatMap Report.countIssues ++ vs.flatten, ?_, ?_⟩
  · unfold issues
    rw [hv]
    rfl
  · rw [ht]
    exact (hp.flatMap_right Report.countIssues).append perm.flatten

theorem project_perm {a b : Option Allocation}
    (c : Checked schema file limits a) (d : Checked schema file limits b)
    (h : c.snapshot = d.snapshot) (p : Profile) :
    (Report.project p c.trace).Perm (Report.project p d.trace) := by
  have hp := materialize_perm (h ▸ c.projected) d.projected
  obtain ⟨us, hu, ht'⟩ := issues_transport hp c.produced
  rw [Except.ok.inj (hu.symm.trans d.produced)] at ht'
  cases p with
  | full => exact ht'
  | quick => exact ht'.filter _

theorem inspect_snapshot {a : Option Allocation} {c : Checked schema file limits a}
    (h : inspect schema s a = .ok c) : c.snapshot = s := by
  unfold inspect at h
  split at h
  · contradiction
  split at h
  · contradiction
  split at h
  · rw [← Except.ok.inj h]
  · contradiction

theorem trace_agree (c : Checked schema file limits (some alloc)) (d : Checked schema file limits)
    (h : c.snapshot = d.snapshot) {items : List (Object × Assembly)}
    (hc : catalogItems schema c.snapshot.forest.objects = .ok items)
    (hi : (tablesOf (items.map Prod.fst)).length ≤ 29) (ok : 5 ∉ alloc.denied) :
    c.trace = d.trace := by
  have hm := materialize_agree alloc hc hi ok
  rw [c.projected, h, d.projected] at hm
  have ht := c.produced
  rw [Except.ok.inj hm, d.produced] at ht
  exact (Except.ok.inj ht).symm

theorem orderFor_supported {a : Option Allocation} {items : List (Object × Assembly)} {ts : List Pair}
    (lo : 4 ≤ (tablesOf (items.map Prod.fst)).length)
    (h : orderFor a items = .ok ts) : supported [] items = true := by
  cases a with
  | none => exact (order_expanded lo h).1
  | some alloc =>
    simp only [orderFor] at h
    split at h
    · omega
    split at h
    · assumption
    · split at h <;> contradiction

private theorem mapM_bindings {α β γ : Type} {xs : List α} {ys : List β}
    {f : α → Except Stop β} {src : α → γ} {dest : β → γ}
    (h : xs.mapM f = .ok ys) (step : ∀ x y, f x = .ok y → dest y = src x) :
    ys.map dest = xs.map src := by
  induction xs generalizing ys with
  | nil => cases Except.ok.inj h; rfl
  | cons x xs ih =>
    rw [List.mapM_cons] at h
    cases hx : f x <;> cases ht : xs.mapM f <;>
      simp [pure, Except.pure, bind, Except.bind, hx, ht] at h
    next v vs =>
      subst ys
      rw [List.map_cons, List.map_cons, step _ _ hx, ih ht]

private theorem projectTable_binding (indexes : List WholeImage.IndexOrder.Pair)
    (pair : Pair) (t : Report.TableData) (h : projectTable indexes pair = .ok t) :
    (t.spec, t.claim, t.indexes.map fun i => (i.spec, i.claim)) =
      (pair.1, pair.2.treeClaim, (WholeImage.IndexOrder.select pair.1.name indexes).map
        fun j => (j.1, j.2.treeClaim)) := by
  rcases pair with ⟨table, tree⟩
  unfold projectTable at h
  dsimp only at h
  split at h
  next cells _ =>
    split at h
    next good =>
      simp only [bind, Except.bind] at h
      split at h
      · contradiction
      next vs hv =>
        cases Except.ok.inj h
        congr 2
        apply mapM_bindings hv
        rintro ⟨idx, a⟩ d hd
        dsimp only at hd
        split at hd
        next data he =>
          split at hd
          · cases Except.ok.inj hd
            exact Prod.ext (index_binding he).1 (index_binding he).2
          · contradiction
        · contradiction
    · contradiction
  · contradiction

theorem checked_bindings {a : Option Allocation} (c : Checked schema file limits a) :
    ∃ items ts, catalogItems schema c.snapshot.forest.objects = .ok items ∧
      orderFor a items = .ok ts ∧ ts.Perm (pairs items) ∧
      c.tables.map (fun t => (t.spec, t.claim, t.indexes.map fun i => (i.spec, i.claim))) =
        ts.map (fun pair => (pair.1, pair.2.treeClaim,
          ((WholeImage.IndexOrder.pairs items).foldl (WholeImage.IndexOrder.link pair.1.name) []).map
            fun j => (j.1, j.2.treeClaim))) := by
  have h := c.projected
  unfold materialize materializeObjects at h
  cases hc : catalogItems schema c.snapshot.forest.objects with
  | error _ => rw [hc] at h; contradiction
  | ok items =>
    simp only [hc, bind, Except.bind] at h
    cases ho : orderFor a items with
    | error _ => rw [ho] at h; contradiction
    | ok ts =>
      simp only [ho] at h
      refine ⟨items, ts, rfl, ho, orderFor_perm ho, ?_⟩
      apply mapM_bindings h
      intro pair t ht
      rw [← IndexOrder.select_links]
      exact projectTable_binding _ pair t ht

theorem catalogItems_binding {items : List (Object × Assembly)}
    (h : catalogItems schema s.forest.objects = .ok items) :
    items.map (fun p => (some p.1, p.2)) =
      s.forest.objects.map (fun p => (objectOf? schema.interp p.1, p.2.assembly)) := by
  unfold catalogItems at h
  simp only [bind, Except.bind] at h
  split at h
  · contradiction
  next os hos =>
    split at h
    · cases Except.ok.inj h
      apply mapM_bindings hos
      rintro ⟨cell, tree⟩ item hi
      dsimp only at hi
      split at hi
      next obj he =>
        split at hi
        · cases Except.ok.inj hi
          simp only [he]
        · contradiction
      · contradiction
    · contradiction

theorem reschedule {a : Option Allocation} (c : Checked schema file limits a)
    (b : Allocation) : ∃ d, inspect schema c.snapshot (some b) = .ok d := by
  obtain ⟨items, ts, hc, ho, hp, _⟩ := checked_bindings c
  have hb : ∃ us, orderFor (some b) items = .ok us := by
    by_cases small : (tablesOf (items.map Prod.fst)).length ≤ 3
    · simp [orderFor, small]
    · have good := orderFor_supported (by omega) ho
      simp [orderFor, small, good]
  obtain ⟨us, hu⟩ := hb
  have hx := c.projected
  simp only [materialize, materializeObjects, hc, ho, bind, Except.bind] at hx
  obtain ⟨ys, hy, pp⟩ := mapM_perm _ (hp.trans (orderFor_perm hu).symm) hx
  have hm : materialize schema c.snapshot (some b) = .ok ys := by
    simp only [materialize, materializeObjects, hc, hu, bind, Except.bind, hy]
  obtain ⟨vs, hv, perm⟩ := issues_transport pp c.produced
  have hq : (Report.project .quick c.trace).Perm (Report.project .quick vs) := perm.filter _
  have quick : Report.project .quick vs = [] ↔ Quick schema ys := by
    rw [← List.length_eq_zero_iff, ← hq.length_eq, List.length_eq_zero_iff, c.quick]
    simp only [Quick, pp.mem_iff]
  have full : vs = [] ↔ Full schema ys := by
    rw [← List.length_eq_zero_iff, ← perm.length_eq, List.length_eq_zero_iff, c.full]
    simp only [Full, Quick, pp.mem_iff]
  unfold inspect
  split
  next _ he => rw [hm] at he; contradiction
  next ts ht =>
    have := Except.ok.inj (ht.symm.trans hm)
    subst ts
    split
    next _ he => rw [hv] at he; contradiction
    next xs he =>
      have := Except.ok.inj (he.symm.trans hv)
      subst xs
      rw [dite_eq_left ⟨quick, full⟩]
      exact ⟨_, rfl⟩

end Silmaril.Proofs.Formats.Sqlite.Integrity.WholeImage
