module

public import Silmaril.Semantics.SQLite.Relational.ForeignKey.IntegerWrites.Distinct.Defs
public import Silmaril.Semantics.SQLite.Relational.ForeignKey.IntegerWrites.Thms
import Silmaril.Proofs.Semantics.SQLite.Relational.ForeignKey.IntegerWrites.Distinct.Named

/-! Catalog correspondence and the single statement gate for both named parents. -/

public section

namespace Silmaril.SQLite.Relational.ForeignKey.IntegerWrites.Distinct

open Silmaril.Relational.ForeignKey (Valid total)

theorem parse_iff (table : String) (n : Name) : Name.parse table = some n ↔ table = n.table :=
  Proofs.SQLite.Relational.ForeignKey.IntegerWrites.Distinct.parse_iff table n

/-- The declaration selects the actual parent population and its named alias. -/
theorem resolved (d : Store) (n : Name) :
    d.snapshot.tables (key n).parentTable = some ⟨parent, d.atParent n⟩ ∧
    (key n).resolveParent parent = some cols ∧ resolve (explicit (key n)) parent [] = some cols :=
  Proofs.SQLite.Relational.ForeignKey.IntegerWrites.Distinct.resolved d n

theorem schema_valid (d : Store) : SchemaValid d.snapshot.catalog :=
  Proofs.SQLite.Relational.ForeignKey.IntegerWrites.Distinct.schema_valid d

/-- The two edges cover the whole FK list of this three-table snapshot. -/
theorem catalog_iff (timing : Timing) (d : Store) :
    d.snapshot.ForeignKeysValid ↔ Valid (engine timing).edges d :=
  Proofs.SQLite.Relational.ForeignKey.IntegerWrites.Distinct.catalog_iff timing d

/-- Only the edge whose declaration names the edited table can change.
Even its delta may be zero, for example if there are no references. -/
theorem parent_local {d : Store} {x : Move d} (name : String) (op : ParentOp)
    (generated : generate d (.parent name op) = .ok x) :
    ∃ n, (key n).parentTable = name ∧ x.after.c = d.c ∧
      ∀ other ≠ n, x.after.atParent other = d.atParent other ∧ x.delta other = 0 :=
  Proofs.SQLite.Relational.ForeignKey.IntegerWrites.Distinct.parent_local name op generated

/-- The change in the whole catalog count is exactly the named edge delta. -/
theorem parent_total (timing : Timing) {d : Store} {x : Move d} (n : Name) (op : ParentOp)
    (generated : generate d (.parent n.table op) = .ok x) :
    (total (engine timing).edges x.after : Int) - total (engine timing).edges d = x.delta n :=
  Proofs.SQLite.Relational.ForeignKey.IntegerWrites.Distinct.parent_total timing n op generated

theorem unknown_parent (d : Store) (name : String) (op : ParentOp)
    (p : name ≠ "p") (q : name ≠ "q") : generate d (.parent name op) = .error .unsupported := by
  simp [generate, Name.parse, p, q]

theorem checked_count (d : Store) (n : Name) :
    checkedCount sem cols d.c.rows (d.atParent n).rows = some (rel.count d.c.rows (d.atParent n).rows) := by
  have h : comparisonsAgree sem cols d.c.rows (d.atParent n).rows = true := agreesWith refs _ _
  simp [checkedCount, h, rel]

/-- Scalar recount agrees on each edge, including the edited parent. -/
theorem checked_delta {d : Store} (x : Move d) (n : Name) :
    (do
      let before ← checkedCount sem cols d.c.rows (d.atParent n).rows
      let after ← checkedCount sem cols x.after.c.rows (x.after.atParent n).rows
      pure ((after : Int) - before)) = some (x.delta n) := by
  rw [checked_count, checked_count, Move.delta, (x.observe n).delta_eq]
  rfl

variable (timing : Timing) (s : Connection Store)

theorem empty_tracks : Tracks (engine timing).edges {} empty := ⟨rfl, rfl⟩

theorem statement_gate (op : Op) (x : Move s.current.db)
    (generated : generate s.current.db op = .ok x)
    (enabled : s.enabled = true) (openTx : s.tx.isSome = true)
    (fresh : s.current.counters.immediate = 0) :
    ((engine timing).write s op).isOk = true ↔ s.force = true ∨
      (if timing .p then 0 else x.delta .p) + (if timing .q then 0 else x.delta .q) = 0 :=
  (engine timing).two_event_gate s op x ⟨timing .p, x.delta .p⟩ ⟨timing .q, x.delta .q⟩
    generated rfl enabled openTx fresh

theorem commit_catalog (t u : Connection Store) (ops : List Op)
    (initial : Tracks (engine timing).edges s.current.counters s.current.db)
    (enabled : s.enabled = true) (ok : (engine timing).writeAll s ops = .ok t)
    (committed : t.commit = some u) : u.current.db.snapshot.ForeignKeysValid :=
  (catalog_iff timing _).mpr
    (localWrites_commit_valid initial ((engine timing).writeAll_local s t ops enabled ok) committed)

end Silmaril.SQLite.Relational.ForeignKey.IntegerWrites.Distinct
