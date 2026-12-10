module

public import Silmaril.Semantics.SQLite.Relational.ForeignKey.Savepoint.Defs
import Silmaril.Proofs.Semantics.SQLite.Relational.ForeignKey.Savepoint.Nested

/-! Savepoint tracking and commit for either generated-write profile. -/

public section

namespace Silmaril.SQLite.Relational.ForeignKey.Savepoint

open Silmaril.Relational.ForeignKey (Edge Valid)
open IntegerWrites (Engine)

variable {DB Op : Type} {edges : List (Edge DB)} {force : Bool} {s t : Connection DB}

theorem begin_tracked (on : s.enabled = true)
    (initial : Tracks edges s.current.counters s.current.db) (begun : s.beginTx = some t) :
    Tracked edges s.force t :=
  Proofs.SQLite.Relational.ForeignKey.Savepoint.begin_tracked on initial begun

theorem save_tracked (h : Tracked edges force s) (name : String) :
    Tracked edges force (s.save name) :=
  Proofs.SQLite.Relational.ForeignKey.Savepoint.save_tracked h name

/-- Exact successors at the newest matching name, even with pending debt. -/
theorem nested_hit (tx : Transaction DB) (ht : s.tx = some tx)
    (name : String) (frame : Frame DB) (newer older : List (String × Frame DB))
    (stack : tx.nested = newer ++ (name, frame) :: older)
    (first : ∀ x ∈ newer, x.1 ≠ name) :
    s.rollbackTo name = some { s with
      current := frame
      tx := some { tx with nested := (name, frame) :: older } } ∧
    s.release name = some { s with tx := some { tx with nested := older } } :=
  Proofs.SQLite.Relational.ForeignKey.Savepoint.nested_hit tx ht name frame newer older stack first

theorem outsideProfile_iff (e : Engine DB Op) (cmd : Command Op) :
    step e s cmd = .error .outsideProfile ↔
      ¬ (s.enabled = true ∧ ∃ tx, s.tx = some tx ∧ tx.outerName = none) :=
  Proofs.SQLite.Relational.ForeignKey.Savepoint.outsideProfile_iff e cmd

theorem missing_iff (e : Engine DB Op) (name : String) (tx : Transaction DB)
    (on : s.enabled = true) (ht : s.tx = some tx) (outer : tx.outerName = none) :
    (step e s (.rollbackTo name) = .error (.missing name) ↔ ∀ x ∈ tx.nested, x.1 ≠ name) ∧
    (step e s (.release name) = .error (.missing name) ↔ ∀ x ∈ tx.nested, x.1 ≠ name) :=
  Proofs.SQLite.Relational.ForeignKey.Savepoint.missing_iff e name tx on ht outer

theorem rollback_tracked (h : Tracked edges force s) (name : String)
    (accepted : s.rollbackTo name = some t) : Tracked edges force t :=
  Proofs.SQLite.Relational.ForeignKey.Savepoint.rollback_tracked h name accepted

theorem release_tracked (h : Tracked edges force s) (name : String)
    (accepted : s.release name = some t) : Tracked edges force t :=
  Proofs.SQLite.Relational.ForeignKey.Savepoint.release_tracked h name accepted

theorem write_tracked (e : Engine DB Op) (h : Tracked e.edges force s)
    (op : Op) (ok : e.write s op = .ok t) : Tracked e.edges force t :=
  Proofs.SQLite.Relational.ForeignKey.Savepoint.write_tracked e h op ok

theorem step_tracked (e : Engine DB Op) (h : Tracked e.edges force s)
    (cmd : Command Op) (ok : step e s cmd = .ok t) : Tracked e.edges force t :=
  Proofs.SQLite.Relational.ForeignKey.Savepoint.step_tracked e h cmd ok

/-- A client retaining the input on error may retry from a tracked state. -/
theorem retry_tracked (e : Engine DB Op) (h : Tracked e.edges force s) (cmd : Command Op) :
    Tracked e.edges force ((step e s cmd).toOption.getD s) := by
  cases w : step e s cmd with
  | error _ => exact h
  | ok _ => exact step_tracked e h cmd w

theorem run_tracked (e : Engine DB Op) (h : Tracked e.edges force s)
    (commands : List (Command Op)) (ok : run e s commands = .ok t) :
    Tracked e.edges force t :=
  Proofs.SQLite.Relational.ForeignKey.Savepoint.run_tracked e h commands ok

theorem commit_iff (h : Tracked edges force s) :
    s.commit.isSome = true ↔ Valid edges s.current.db :=
  Proofs.SQLite.Relational.ForeignKey.Savepoint.commit_iff h

/-- BEGIN and an arbitrary interleaving of generated writes and nested
controls. Only the initial database and counters must be tracked. -/
theorem run_commit_valid (e : Engine DB Op) (commands : List (Command Op))
    {begun committed : Connection DB} (on : s.enabled = true)
    (initial : Tracks e.edges s.current.counters s.current.db) (start : s.beginTx = some begun)
    (success : run e begun commands = .ok t) (finish : t.commit = some committed) :
    Valid e.edges committed.current.db :=
  commit_valid e.edges (run_tracked e (begin_tracked on initial start) commands success).current finish

end Silmaril.SQLite.Relational.ForeignKey.Savepoint
