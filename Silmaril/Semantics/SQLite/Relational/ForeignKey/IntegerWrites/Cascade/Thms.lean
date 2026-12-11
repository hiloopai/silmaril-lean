module

public import Silmaril.Semantics.SQLite.Relational.ForeignKey.IntegerWrites.Cascade.Defs
public import Silmaril.Semantics.SQLite.Relational.ForeignKey.IntegerWrites.Thms
import Silmaril.Proofs.Semantics.SQLite.Relational.ForeignKey.IntegerWrites.Cascade.Schedule

/-! Exact row effects and admission of a two-level DELETE CASCADE. -/

public section

namespace Silmaril.SQLite.Relational.ForeignKey.IntegerWrites.Cascade

open Silmaril.Relational.ForeignKey (Relation Valid)

theorem resolved (d : Store) :
    d.snapshot.tables fk.parentTable = some ⟨parent, d.p⟩ ∧
    d.snapshot.tables leafKey.parentTable = some ⟨middle, d.m⟩ ∧
    resolve (explicit fk) parent [] = some [(0, 0)] ∧
    resolve (explicit leafKey) middle [] = some [(0, 0)] :=
  ⟨rfl, rfl, by decide, by decide⟩

theorem catalog_iff (d : Store) : d.snapshot.ForeignKeysValid ↔ Valid [upper, lower] d :=
  Proofs.SQLite.Relational.ForeignKey.IntegerWrites.Cascade.catalog_iff d

/-- The signed plan uses these two counts through `Plan.events_eq`. -/
theorem checked_counts (d : Store) :
    checkedCount sem [(0, 0)] d.m.rows d.p.rows = some (upper.count d) ∧
    checkedCount sem [(0, 0)] d.l.rows d.m.rows = some (lower.count d) :=
  Proofs.SQLite.Relational.ForeignKey.IntegerWrites.Cascade.checked_counts d

/-- Propagate exactly the existing DELETE CASCADE action. -/
theorem induced_iff {C P K : Type} (r : Relation C P K) (ps : List P)
    (cut : P → Bool) (c : C) (force : Bool) :
    induced r ps cut c = true ↔ ∃ p ∈ ps, cut p = true ∧
      actionFor r { onDelete := .cascade } true force c p none false () () = some .delete :=
  Proofs.SQLite.Relational.ForeignKey.IntegerWrites.Cascade.induced_iff r ps cut c force

/-- A surviving child is exempt or retains a parent witness. -/
theorem cascade_holds {C P K : Type} (r : Relation C P K) (cut : P → Bool)
    {cs cs' : List C} {ps ps' : List P}
    (parents : ps'.Perm (ps.filter fun p => !cut p))
    (children : cs'.Perm (cs.filter fun c => !induced r ps cut c))
    (holds : r.Holds cs ps) : r.Holds cs' ps' :=
  Proofs.SQLite.Relational.ForeignKey.IntegerWrites.Cascade.cascade_holds r cut parents children holds

theorem schedule_exact (d : Store) (enabled : Bool) (id : Int64) :
    Exact d enabled id (schedule d enabled id).after :=
  Proofs.SQLite.Relational.ForeignKey.IntegerWrites.Cascade.schedule_exact d enabled id

theorem schedule_valid (d : Store) (id : Int64) (h : Valid [upper, lower] d) :
    Valid [upper, lower] (schedule d true id).after :=
  Proofs.SQLite.Relational.ForeignKey.IntegerWrites.Cascade.schedule_valid d id h

/-- Each edge has zero net change after both levels of the statement. -/
theorem clean_events (d : Store) (id : Int64) (h : Valid [upper, lower] d) :
    (schedule d true id).plan.events = [⟨false, 0⟩, ⟨false, 0⟩] :=
  Proofs.SQLite.Relational.ForeignKey.IntegerWrites.Cascade.clean_events d id h

/-- Effect of the actual executor, regardless of initial FK satisfaction. -/
theorem write_exact (depth : Nat) (s t : Connection Store) (id : Int64)
    (accepted : (engine depth).write s id = .ok t) :
    Exact s.current.db s.enabled id t.current.db :=
  Proofs.SQLite.Relational.ForeignKey.IntegerWrites.Cascade.write_exact depth s t id accepted

theorem write_valid (depth : Nat) (s t : Connection Store) (id : Int64)
    (on : s.enabled = true) (valid : s.current.db.snapshot.ForeignKeysValid)
    (accepted : (engine depth).write s id = .ok t) : t.current.db.snapshot.ForeignKeysValid :=
  Proofs.SQLite.Relational.ForeignKey.IntegerWrites.Cascade.write_valid depth s t id on valid accepted

/-- Admission fails even when there is no target row. No state is returned. -/
theorem depth_refused (depth : Nat) (s : Connection Store) (id : Int64)
    (on : s.enabled = true) (shallow : depth < 2) :
    (engine depth).write s id = .error .depthLimit :=
  Proofs.SQLite.Relational.ForeignKey.IntegerWrites.Cascade.depth_refused depth s id on shallow

/-- On a clean tracked connection the only modeled refusal is the depth limit. -/
theorem admitted_iff (depth : Nat) (s : Connection Store) (id : Int64)
    (on : s.enabled = true) (valid : Valid [upper, lower] s.current.db)
    (tracked : Tracks [upper, lower] s.current.counters s.current.db) :
    ((engine depth).write s id).isOk = true ↔ 2 ≤ depth :=
  Proofs.SQLite.Relational.ForeignKey.IntegerWrites.Cascade.admitted_iff depth s id on valid tracked

end Silmaril.SQLite.Relational.ForeignKey.IntegerWrites.Cascade
