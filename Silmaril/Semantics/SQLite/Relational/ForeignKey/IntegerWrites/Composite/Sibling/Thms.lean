module

public import Silmaril.Semantics.SQLite.Relational.ForeignKey.IntegerWrites.Composite.Sibling.Defs
public import Silmaril.Semantics.SQLite.Relational.ForeignKey.IntegerWrites.Composite.Thms
public import Silmaril.Semantics.SQLite.Relational.ForeignKey.IntegerWrites.Cascade.Thms
public import Silmaril.Semantics.SQLite.Relational.ForeignKey.Statement.Planned.Thms
import Silmaril.Proofs.Semantics.SQLite.Relational.ForeignKey.IntegerWrites.Composite.Sibling.Schedule

public section

namespace Silmaril.SQLite.Relational.ForeignKey.IntegerWrites.Composite.Sibling

open Silmaril.Relational.ForeignKey (Valid)

/-- Match the enabled DELETE action of the chosen edge on the original parent. -/
theorem hit_iff (d : Store) (id : Int64) (rev : Bool) (c : TableRow model child) :
    hit d id rev c = true ↔ ∃ p ∈ d.p.rows, target id p = true ∧
      actionFor (rel rev) (if rev then config.active else config.passive)
        true false c p none false () () = some .delete := by
  cases rev <;> exact Cascade.induced_iff _ _ _ _ false

/-- The parent rowid addresses at most one occurrence. -/
theorem target_unique (d : Store) (id : Int64) :
    (d.p.rows.filter (target id)).length ≤ 1 :=
  Proofs.SQLite.Relational.ForeignKey.IntegerWrites.Composite.Sibling.target_unique
    d id

/-- Either NULL component exempts the child from both actions. -/
theorem null_kept (d : Store) (id : Int64) (c : TableRow model child)
    (h : c.get 0 = .null ∨ c.get 1 = .null) : removed d id c = false :=
  Proofs.SQLite.Relational.ForeignKey.IntegerWrites.Composite.Sibling.null_kept
    d id c h

/-- Either order deletes exactly the union of matching occurrences. -/
theorem sibling_cascade_exact (d : Store) (id : Int64) (first : Bool)
    {depth : Nat} (room : 1 ≤ depth) : Exact d id (schedule d id first room).after :=
  Proofs.SQLite.Relational.ForeignKey.IntegerWrites.Composite.Sibling.sibling_cascade_exact
    d id first room

/-- The second pass selects precisely its matches missed by the first. -/
theorem second_pass (d : Store) (id : Int64) (first : Bool) :
    ((TableEdit.eraseWhere d.c (hit d id first)).after.rows.filter (hit d id (!first))).Perm
      (d.c.rows.filter fun c => hit d id (!first) c && !hit d id first c) :=
  Proofs.SQLite.Relational.ForeignKey.IntegerWrites.Composite.Sibling.second_pass
    d id first

/-- Each edge still holds on the common survivors. -/
theorem survivors_valid {d b : Store} {id : Int64} (h : Valid edges d)
    (exactRows : Exact d id b) : Valid edges b :=
  Proofs.SQLite.Relational.ForeignKey.IntegerWrites.Composite.Sibling.survivors_valid
    h exactRows

/-- Both immediate deltas are zero for the completed candidate. -/
theorem clean_events (d : Store) (id : Int64) (first : Bool)
    {depth : Nat} (room : 1 ≤ depth) (initial : Valid edges d) :
    (plan config (schedule d id first room)).events = [⟨false, 0⟩, ⟨false, 0⟩] :=
  Proofs.SQLite.Relational.ForeignKey.IntegerWrites.Composite.Sibling.clean_events
    d id first room initial

/-- Apply the statement gate once, then test direct commit in the same transaction. -/
theorem sibling_statement (s : Connection Store) (id : Int64) (first : Bool)
    {depth : Nat} (room : 1 ≤ depth)
    (on : s.enabled = true) (openTx : s.tx.isSome = true) (mode : s.force = false)
    (tracked : Tracks edges s.current.counters s.current.db) (initial : Valid edges s.current.db) :
    let x := schedule s.current.db id first room
    ∃ t, s.statement x.after (plan config x).events = some t ∧
      t.current.db = x.after ∧ t.tx = s.tx ∧ Valid edges t.current.db ∧
      t.current.counters.pending = 0 ∧ t.commit.isSome = true :=
  Proofs.SQLite.Relational.ForeignKey.IntegerWrites.Composite.Sibling.sibling_statement
    s id first room on openTx mode tracked initial

/-- Compare row populations, without identifying the two edit traces. -/
theorem orders_agree (d : Store) (id : Int64) {depth : Nat} (room : 1 ≤ depth) :
    let a := (schedule d id true room).after
    let b := (schedule d id false room).after
    a.p.rows.Perm b.p.rows ∧ a.c.rows.Perm b.c.rows := by
  obtain ⟨p, c⟩ := sibling_cascade_exact d id true room
  obtain ⟨q, e⟩ := sibling_cascade_exact d id false room
  exact ⟨p.trans q.symm, c.trans e.symm⟩

/-- The unchanged generator continues to refuse the second acting edge. -/
theorem generator_refuses (s : Connection Store) (op : Op) :
    (engine config).write s op = .error .unsupported :=
  unsupported config s op (.inl (by decide))

end Silmaril.SQLite.Relational.ForeignKey.IntegerWrites.Composite.Sibling
