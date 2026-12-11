module

public import Silmaril.Semantics.SQLite.Relational.ForeignKey.IntegerWrites.Composite.Generate
import Silmaril.Proofs.Semantics.SQLite.Relational.ForeignKey.IntegerWrites.Composite.Statement

public section

namespace Silmaril.SQLite.Relational.ForeignKey.IntegerWrites.Composite

variable (cfg : Config) (s : Connection Store) (op : Op)

theorem checked_delta (rev : Bool) {d : Store} (x : Patch d) :
    (do
      let before ← checkedCount sem (pairs rev) d.c.rows d.p.rows
      let after ← checkedCount sem (pairs rev) x.after.c.rows x.after.p.rows
      pure ((after : Int) - before)) = some (delta rev x) := by
  rw [checked_count, checked_count, delta, (x.observe (pairs rev) (scan rev)).delta_eq]
  rfl

theorem empty_tracks : Tracks (engine cfg).edges {} empty := ⟨rfl, rfl⟩

/-- An active UPDATE CASCADE assigns the new key in requested order. -/
theorem cascade_order (force : Bool) (k : Tuple)
    (old : TableRow model parent) (c : TableRow model child)
    (policy : cfg.active.onUpdate = .cascade) (changed : k ≠ values old)
    (hit : (rel true).references c old = true) :
    action cfg true force (some k) old c = some (.assign (row false c.rowId (k.2, k.1))) := by
  simp [action, actionFor, effect, changed, hit, policy, Prod.swap]

theorem unsupported (h : cfg.passive.onDelete ≠ .noAction ∨ cfg.passive.onUpdate ≠ .noAction) :
    (engine cfg).write s op = .error .unsupported :=
  Proofs.SQLite.Relational.ForeignKey.IntegerWrites.Composite.unsupported
    cfg s op h

theorem statement_gate (x : Patch s.current.db)
    (generated : generate cfg s.enabled s.force s.current.db op = .ok x)
    (enabled : s.enabled = true) (openTx : s.tx.isSome = true)
    (fresh : s.current.counters.immediate = 0) :
    ((engine cfg).write s op).isOk = true ↔ s.force = true ∨
      (if cfg.active.deferred then 0 else delta true x) +
      (if cfg.passive.deferred then 0 else delta false x) = 0 :=
  Proofs.SQLite.Relational.ForeignKey.IntegerWrites.Composite.statement_gate
    cfg s op x generated enabled openTx fresh

/-- Even a cascade that repairs its own FK must pass the other FK's
statement gate if it changes the number of violations there. -/
theorem passive_gate (x : Patch s.current.db)
    (generated : generate cfg s.enabled s.force s.current.db op = .ok x)
    (enabled : s.enabled = true) (openTx : s.tx.isSome = true)
    (fresh : s.current.counters.immediate = 0)
    (active : delta true x = 0) (passive : delta false x ≠ 0) :
    ((engine cfg).write s op).isOk = true ↔ s.force = true ∨ cfg.passive.deferred = true := by
  rw [statement_gate cfg s op x generated enabled openTx fresh]
  cases cfg.passive.deferred <;> simp [active, passive]

theorem commit_clean (t u : Connection Store) (ops : List Op)
    (initial : Tracks (engine cfg).edges s.current.counters s.current.db)
    (on : s.enabled = true) (ok : (engine cfg).writeAll s ops = .ok t)
    (committed : t.commit = some u) (rev : Bool) (id : Nat) :
    diagnostics model sem (snapshot u.current.db) [] "c" u.current.db.c
      (explicit (fk rev)) id = some [] :=
  Proofs.SQLite.Relational.ForeignKey.IntegerWrites.Composite.commit_clean
    cfg s t u ops initial on ok committed rev id

/-- Swapping which FK is violated leaves the total unchanged. A deferred
repair cannot cancel a new immediate violation at the statement boundary. -/
theorem mixed_transfer (x : Patch s.current.db)
    (generated : generate cfg s.enabled s.force s.current.db op = .ok x)
    (enabled : s.enabled = true) (openTx : s.tx.isSome = true)
    (fresh : s.current.counters.immediate = 0)
    (timing : cfg.active.deferred = false ∧ cfg.passive.deferred = true)
    (effects : delta true x = 1 ∧ delta false x = -1) :
    ((engine cfg).write s op).isOk = true ↔ s.force = true := by
  rw [statement_gate cfg s op x generated enabled openTx fresh]
  simp [timing.1, timing.2, effects.1]

end Silmaril.SQLite.Relational.ForeignKey.IntegerWrites.Composite
