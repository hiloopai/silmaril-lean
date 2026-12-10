module

public import Silmaril.Semantics.SQLite.Relational.ForeignKey.IntegerWrites.Composite.Generate

public section

namespace Silmaril.Proofs.SQLite.Relational.ForeignKey.IntegerWrites.Composite

open Silmaril.SQLite.Relational.ForeignKey
open Silmaril.SQLite.Relational.ForeignKey.IntegerWrites (Engine Patch Refusal model sem)
open Silmaril.SQLite.Relational.ForeignKey.IntegerWrites.Composite

variable (cfg : Config) (s : Connection Store) (op : Op)

theorem unsupported (h : cfg.passive.onDelete ≠ .noAction ∨ cfg.passive.onUpdate ≠ .noAction) :
    (engine cfg).write s op = .error .unsupported := by
  have hs : supported cfg = false := by
    rcases h with h | h <;> simp [supported, h]
  simp [Engine.write, engine, generate, hs, bind, Except.bind]

theorem statement_gate (x : Patch s.current.db)
    (generated : generate cfg s.enabled s.force s.current.db op = .ok x)
    (enabled : s.enabled = true) (openTx : s.tx.isSome = true)
    (fresh : s.current.counters.immediate = 0) :
    ((engine cfg).write s op).isOk = true ↔ s.force = true ∨
      (if cfg.active.deferred then 0 else delta true x) +
      (if cfg.passive.deferred then 0 else delta false x) = 0 := by
  have events : (plan cfg x).events =
      [⟨cfg.active.deferred, delta true x⟩, ⟨cfg.passive.deferred, delta false x⟩] := rfl
  simp only [Engine.write, engine, generated, bind, Except.bind, events]
  by_cases ok : (if cfg.active.deferred then 0 else delta true x) +
      (if cfg.passive.deferred then 0 else delta false x) = 0
  all_goals cases a : cfg.active.deferred <;> cases b : cfg.passive.deferred <;> cases f : s.force <;>
    simp_all [Connection.statement, account, Counters.add,
      pure, Except.pure, Except.isOk, Except.toBool]

theorem commit_clean (t u : Connection Store) (ops : List Op)
    (initial : Tracks (engine cfg).edges s.current.counters s.current.db)
    (on : s.enabled = true) (ok : (engine cfg).writeAll s ops = .ok t)
    (committed : t.commit = some u) (rev : Bool) (id : Nat) :
    diagnostics model sem (snapshot u.current.db) [] "c" u.current.db.c
      (explicit (fk rev)) id = some [] := by
  have valid := localWrites_commit_valid initial ((engine cfg).writeAll_local s t ops on ok) committed
  apply (diagnostics_empty_iff _ [] "c" _ u.current.db.p _ id (pairs rev)
    (by rfl) (resolved rev)).mpr
  exact valid (link cfg rev) (by cases rev <;> simp [engine])

end Silmaril.Proofs.SQLite.Relational.ForeignKey.IntegerWrites.Composite
