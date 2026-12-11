module
public import Silmaril.Formats.Sqlite.Integrity.Resolved.Unique.Paired.Defs
import Silmaril.Formats.Sqlite.Integrity.Resolved.Unique.Thms

public section
namespace Silmaril.Proofs.Formats.Sqlite.Integrity.Resolved.Unique.Paired
open Silmaril.Formats Silmaril.Formats.Sqlite Silmaril.Formats.Sqlite.Integrity
open Silmaril.Formats.Sqlite.Integrity.Resolved.Unique
open Silmaril.Formats.Sqlite.Integrity.Resolved.Unique.Paired
open WholeImage (projectTable indexData?)

variable {file : Bytes} {limits : BTree.Wire.Tree.Limits} {s : WholeImage.Snapshot file limits}
  {o : Schema.IndexMetadata.Observation}

private theorem companion_slot {d : Declaration} {x : Option (Slot s)}
    (c : Companion d x (some o)) :
    ∃ e : Slot s, x = some e ∧ e.1.record[4]? ≠ some .null ∧
      (explicit c).2 = e.2.assembly ∧ (explicit c).1.table = d.base.row.name := by
  cases c with
  | @present e _ r md hr hc hs _ _ _ =>
    refine ⟨e, rfl, ?_, rfl, rfl⟩
    rw [← hc, md.catalog, hs.2.2.2.2.2.1]
    simp [Schema.IndexMetadata.Origin.sql?]

variable (b : Binding s (some o))

theorem load_order :
    ∃ e : Slot s, b.slots.extra = some e ∧ (explicit b.extra).2 = e.2.assembly ∧
      (s.forest.objects = [b.slots.owner, b.slots.auto, e] ∨
       s.forest.objects = [b.slots.owner, e, b.slots.auto]) ∧
      s.forest.objects.tail.foldl (fun prior x =>
        if x.1.record[4]? = some .null then prior
        else WholeImage.IndexOrder.link (owner b).1.name prior (explicit b.extra))
          [b.automatic] = schedule b := by
  obtain ⟨e, he, hn, ht, _⟩ := companion_slot b.extra
  have ha : b.slots.auto.1.record[4]? = some .null := by rw [b.original]; rfl
  have hc := b.slots.covers
  rw [he] at hc
  refine ⟨e, he, ht, hc, ?_⟩
  rcases hc with h | h <;> rw [h] <;> simp [ha, hn, schedule]

theorem selected :
    schedule b = [explicit b.extra, b.automatic] ∧
      WholeImage.IndexOrder.select (owner b).1.name (schedule b) = schedule b := by
  obtain ⟨_, _, _, _, he⟩ := companion_slot b.extra
  have ex : SameName (owner b).1.name (explicit b.extra).1.table := by rw [he]; rfl
  have au : SameName (owner b).1.name b.automatic.1.table := rfl
  simp [schedule, WholeImage.IndexOrder.link, WholeImage.IndexOrder.select, ex, au]

private theorem projected_indexes {xs : List WholeImage.IndexOrder.Pair}
    {vs : List Report.IndexData} {f : WholeImage.IndexOrder.Pair → Except WholeImage.Stop Report.IndexData}
    (h : xs.mapM f = .ok vs)
    (one : ∀ x v, f x = .ok v → indexData? x.2 x.1 = some v) :
    List.Forall₂ (fun x v => indexData? x.2 x.1 = some v) xs vs := by
  induction xs generalizing vs with
  | nil => cases Except.ok.inj h; exact .nil
  | cons x xs ih =>
    rw [List.mapM_cons] at h
    cases hx : f x <;> cases ht : xs.mapM f <;>
      simp [pure, Except.pure, Bind.bind, Except.bind, hx, ht] at h
    next v vs => subst_vars; exact .cons (one _ _ hx) (ih ht)

theorem projection (c : Checked b) :
    c.table.spec = (owner b).1 ∧ c.table.claim = (owner b).2.treeClaim ∧
      (∃ cells, WholeImage.tableCells? (owner b).2 = some cells ∧
        c.table.rows = cells.map (owner b).1.row) ∧
      List.Forall₂ (fun x v => indexData? x.2 x.1 = some v)
        [explicit b.extra, b.automatic] c.table.indexes := by
  have h := c.projected
  unfold projectTable at h
  dsimp only [owner] at h
  split at h
  next cells hcells =>
    split at h
    next _ =>
      simp only [Bind.bind, Except.bind] at h
      split at h
      · contradiction
      next vs hv =>
        rw [← Except.ok.inj h]
        refine ⟨rfl, rfl, ⟨cells, hcells, rfl⟩, ?_⟩
        rw [← (selected b).1, ← (selected b).2]
        apply projected_indexes hv
        rintro ⟨idx, a⟩ v hv'
        dsimp only at hv'
        split at hv'
        next data he =>
          split at hv'
          · cases Except.ok.inj hv'; exact he
          · contradiction
        · contradiction
    · contradiction
  · contradiction

theorem same_trace {other : Bytes} {bounds : BTree.Wire.Tree.Limits}
    {s' : WholeImage.Snapshot other bounds} {o' : Schema.IndexMetadata.Observation}
    (b' : Binding s' (some o')) (c : Checked b) (c' : Checked b')
    (hd : b.decl = b'.decl) (ht : owner b = owner b')
    (he : explicit b.extra = explicit b'.extra) (ha : b.automatic = b'.automatic) :
    c.trace = c'.trace := by
  have hs : schedule b = schedule b' := by rw [(selected b).1, (selected b').1, he, ha]
  have hp := c.projected
  rw [hs, ht, c'.projected] at hp
  have hr : rowSchema b = rowSchema b' := by unfold rowSchema; rw [hd]
  have hi := c.produced
  rw [← Except.ok.inj hp, hr, c'.produced] at hi
  exact (Except.ok.inj hi).symm

theorem view_pass (c : Checked b) (p : Profile) (n : Report.Budget) :
    Report.observe p n c.trace = ⟨[], 0⟩ ↔ WholeImage.Logical p (rowSchema b) [c.table] := by
  have empty : Report.observe p n c.trace = ⟨[], 0⟩ ↔ Report.project p c.trace = [] := by
    cases n <;> simp [Report.observe, Report.View.cap, Nat.ne_of_gt (Report.effective_pos _)]
  rw [empty]
  cases p with
  | quick => exact c.quick
  | full => exact c.full

theorem pass_iff (p : Profile) (n : Report.Budget) :
    run b p n = .ok ⟨[], 0⟩ ↔
      ∃ c, inspect b = .ok c ∧ WholeImage.Logical p (rowSchema b) [c.table] := by
  unfold run
  cases inspect b with
  | error e => simp [Except.map]
  | ok c => simpa [Except.map] using view_pass b c p n

theorem phases (c : Checked b) :
    ∃ rows, Report.rowIssues (rowSchema b) c.table = .ok rows ∧
      c.trace = Report.countIssues c.table ++ rows := by
  obtain ⟨gs, hg, ht⟩ := WholeImage.issues_phases c.produced
  rw [List.mapM_cons] at hg
  cases h : Report.rowIssues (rowSchema b) c.table with
  | error why => rw [h] at hg; contradiction
  | ok rows =>
    rw [h] at hg
    have eq : [rows] = gs := Except.ok.inj hg
    exact ⟨rows, rfl, by simp [← eq, ht]⟩

theorem producer_stop {t : Report.TableData} {e : WholeImage.Stop}
    (hp : WholeImage.projectTable (schedule b) (owner b) = .ok t)
    (hi : WholeImage.issues (rowSchema b) [t] = .error e) : inspect b = .error e := by
  unfold inspect
  split
  next _ h => rw [hp] at h; contradiction
  next table h =>
    have := Except.ok.inj (h.symm.trans hp)
    subst table
    split
    next why hh => exact congrArg Except.error (Except.error.inj (hh.symm.trans hi))
    next _ hh => rw [hi] at hh; contradiction

end Silmaril.Proofs.Formats.Sqlite.Integrity.Resolved.Unique.Paired
