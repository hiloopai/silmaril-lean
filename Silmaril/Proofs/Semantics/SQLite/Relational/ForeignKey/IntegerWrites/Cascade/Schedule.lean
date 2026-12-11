module

public import Silmaril.Semantics.SQLite.Relational.ForeignKey.IntegerWrites.Cascade.Defs
import Silmaril.Semantics.SQLite.Relational.ForeignKey.IntegerWrites.Thms

public section

namespace Silmaril.Proofs.SQLite.Relational.ForeignKey.IntegerWrites.Cascade

open Silmaril.SQLite.Relational
open Silmaril.SQLite.Relational.ForeignKey
open Silmaril.SQLite.Relational.ForeignKey.IntegerWrites (Engine model sem parent fk eraseWhere_exact)
open Silmaril.SQLite.Relational.ForeignKey.IntegerWrites.Cascade
open Silmaril.Relational.ForeignKey (Relation Edge Valid changes)

theorem catalog_iff (d : Store) : d.snapshot.ForeignKeysValid ↔ Valid [upper, lower] d := by
  have m : fk.holds d.snapshot.tables d.m = true ↔
      upper.relation.Holds d.m.rows d.p.rows :=
    catalog_holds_iff _ d.m d.p fk [(0, 0)] rfl (by decide)
  have l : leafKey.holds d.snapshot.tables d.l = true ↔
      lower.relation.Holds d.l.rows d.m.rows :=
    catalog_holds_iff _ d.l d.m leafKey [(0, 0)] rfl (by decide)
  constructor
  · intro h e mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · apply m.mp
      have hm := h "m" middle d.m rfl
      exact List.all_eq_true.mp hm fk (by simp [middle])
    · apply l.mp
      have hl := h "l" leaf d.l rfl
      exact List.all_eq_true.mp hl leafKey (by simp [leaf, IntegerWrites.childWith])
  · intro h name schema table found
    simp only [Store.snapshot] at found
    split at found
    · cases found
      rfl
    split at found
    · cases found
      change [fk].all _ = true
      simp [m.mpr (h upper (by simp))]
    split at found
    · cases found
      change [leafKey].all _ = true
      simp [l.mpr (h lower (by simp))]
    · contradiction

theorem induced_iff {C P K : Type} (r : Relation C P K) (ps : List P)
    (cut : P → Bool) (c : C) (force : Bool) :
    induced r ps cut c = true ↔ ∃ p ∈ ps, cut p = true ∧
      actionFor r { onDelete := .cascade } true force c p none false () () = some .delete := by
  have action (p : P) :
      actionFor r { onDelete := .cascade } true force c p none false () () = some .delete ↔
        r.references c p = true := by
    cases h : r.references c p <;> simp [actionFor, effect, h]
  simp [induced, action]

theorem checked_counts (d : Store) :
    checkedCount sem [(0, 0)] d.m.rows d.p.rows = some (upper.count d) ∧
    checkedCount sem [(0, 0)] d.l.rows d.m.rows = some (lower.count d) := by
  have agree : comparisonsAgree sem [(0, 0)] d.m.rows d.p.rows = true ∧
      comparisonsAgree sem [(0, 0)] d.l.rows d.m.rows = true := by
    constructor <;> simp only [comparisonsAgree, List.all_eq_true, List.any_eq_true,
      Bool.or_eq_true, List.mem_singleton, beq_iff_eq, forall_eq, exists_eq_left]
    all_goals
      intro c _
      rcases IntegerWrites.admitted (c.get 0) (c.cell 0).property with h | ⟨a, hc⟩
      · left
        change model.isNull (c.get 0) = true
        rw [h]
        rfl
      right
      intro p _
      rcases IntegerWrites.admitted (p.get 0) (p.cell 0).property with h | ⟨b, hp⟩
      · left
        change model.isNull (p.get 0) = true
        rw [h]
        rfl
      right
      change compareChild (.strict .integer) none (c.get 0) (p.get 0) =
        some (decide (c.get 0 = p.get 0))
      simp [hc, hp, IntegerWrites.scalar_integer]
  simp only [checkedCount, agree.1, agree.2, ↓reduceIte]
  exact ⟨rfl, rfl⟩

theorem cascade_holds {C P K : Type} (r : Relation C P K) (cut : P → Bool)
    {cs cs' : List C} {ps ps' : List P}
    (parents : ps'.Perm (ps.filter fun p => !cut p))
    (children : cs'.Perm (cs.filter fun c => !induced r ps cut c))
    (holds : r.Holds cs ps) : r.Holds cs' ps' := by
  intro c mem
  obtain ⟨old, kept⟩ := List.mem_filter.mp (children.mem_iff.mp mem)
  have ok := (r.ok_iff ps c).mpr (holds c old)
  apply (r.ok_iff ps' c).mp
  by_cases exempt : r.components.any (r.childNull c) = true
  · simp [Relation.ok, exempt]
  simp only [Relation.ok, Bool.or_eq_true, List.any_eq_true] at ok ⊢
  rcases ok with h | ⟨p, hp, witness⟩
  · exact .inl h
  right
  refine ⟨p, parents.mem_iff.mpr (List.mem_filter.mpr ⟨hp, ?_⟩), witness⟩
  have ref : r.references c p = true := by simp [Relation.references, exempt, witness]
  by_cases deleted : cut p = true
  · have gone : induced r ps cut c = true :=
      List.any_eq_true.mpr ⟨p, hp, by simp [deleted, ref]⟩
    simp [gone] at kept
  · simp [deleted]

theorem schedule_exact (d : Store) (enabled : Bool) (id : Int64) :
    Exact d enabled id (schedule d enabled id).after :=
  ⟨eraseWhere_exact _ _, eraseWhere_exact _ _, eraseWhere_exact _ _⟩

private theorem survivors_valid {d after : Store} {id : Int64}
    (h : Valid [upper, lower] d) (survivors : Exact d true id after) :
    Valid [upper, lower] after := by
  obtain ⟨p, m, l⟩ := survivors
  intro e mem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact cascade_holds upper.relation (rootCut id) p m (h upper (by simp))
  · exact cascade_holds lower.relation (middleCut d true id) m l (h lower (by simp))

theorem schedule_valid (d : Store) (id : Int64) (h : Valid [upper, lower] d) :
    Valid [upper, lower] (schedule d true id).after :=
  survivors_valid h (schedule_exact d true id)

theorem clean_events (d : Store) (id : Int64) (h : Valid [upper, lower] d) :
    (schedule d true id).plan.events = [⟨false, 0⟩, ⟨false, 0⟩] := by
  have zero (e : Edge Store) (mem : e ∈ [upper, lower]) :
      e.count d = 0 ∧ e.count (schedule d true id).after = 0 :=
    ⟨(e.relation.count_zero_iff _ _).mpr (h e mem),
     (e.relation.count_zero_iff _ _).mpr (schedule_valid d id h e mem)⟩
  rw [(schedule d true id).plan.events_eq]
  simp only [changes, List.map_cons, List.map_nil, (zero upper (by simp)).1,
    (zero upper (by simp)).2, (zero lower (by simp)).1, (zero lower (by simp)).2]
  rfl

theorem write_exact (depth : Nat) (s t : Connection Store) (id : Int64)
    (accepted : (engine depth).write s id = .ok t) :
    Exact s.current.db s.enabled id t.current.db := by
  obtain ⟨x, generated, gate⟩ := ((engine depth).write_iff s t id).mp accepted
  simp only [engine] at generated
  split at generated
  · contradiction
  · cases generated
    simp [Connection.statement, Option.bind_eq_some_iff, engine] at gate
    have same : t.current.db = (schedule s.current.db s.enabled id).after := by
      grind [Connection.finish]
    rw [same]
    exact schedule_exact _ _ _

theorem write_valid (depth : Nat) (s t : Connection Store) (id : Int64)
    (on : s.enabled = true) (valid : s.current.db.snapshot.ForeignKeysValid)
    (accepted : (engine depth).write s id = .ok t) : t.current.db.snapshot.ForeignKeysValid := by
  have survivors := write_exact depth s t id accepted
  rw [on] at survivors
  exact (catalog_iff _).mpr (survivors_valid ((catalog_iff _).mp valid) survivors)

theorem depth_refused (depth : Nat) (s : Connection Store) (id : Int64)
    (on : s.enabled = true) (shallow : depth < 2) :
    (engine depth).write s id = .error .depthLimit := by
  simp [Engine.write, engine, on, shallow, bind, Except.bind]

theorem admitted_iff (depth : Nat) (s : Connection Store) (id : Int64)
    (on : s.enabled = true) (valid : Valid [upper, lower] s.current.db)
    (tracked : Tracks [upper, lower] s.current.counters s.current.db) :
    ((engine depth).write s id).isOk = true ↔ 2 ≤ depth := by
  by_cases shallow : depth < 2
  · rw [depth_refused depth s id on shallow]
    simp [show ¬ 2 ≤ depth by omega, Except.isOk, Except.toBool]
  have pending : s.current.counters.pending = 0 := by
    rw [tracked.2, (Silmaril.Relational.ForeignKey.total_zero_iff _ _).mpr valid]
    rfl
  unfold Counters.pending at pending
  have gate := clean_events s.current.db id valid
  cases tx : s.tx.isSome <;> cases f : s.force <;>
    simp [Engine.write, engine, on, shallow, bind, Except.bind, gate, Connection.statement,
      tx, f, tracked.1, Counters.pending, pending, account, Counters.add, pure, Except.pure,
      Except.isOk, Except.toBool, show 2 ≤ depth by omega]

end Silmaril.Proofs.SQLite.Relational.ForeignKey.IntegerWrites.Cascade
