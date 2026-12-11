module

public import Silmaril.Semantics.SQLite.Relational.ForeignKey.Savepoint.Defs
import Silmaril.Proofs.Semantics.SQLite.Relational.ForeignKey.Savepoint.Nested
import Silmaril.Proofs.Semantics.SQLite.Relational.ForeignKey.Savepoint.Outer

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

theorem save_tracked {root : DB → Option String → Prop} (h : Tracked edges force s root)
    (name : String) : Tracked edges force (s.save name) root :=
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

theorem write_tracked {root : DB → Option String → Prop} (e : Engine DB Op)
    (h : Tracked e.edges force s root) (op : Op) (ok : e.write s op = .ok t) :
    Tracked e.edges force t root :=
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

theorem commit_iff {root : DB → Option String → Prop} (h : Tracked edges force s root) :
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

/-! Both kinds of transaction with a clean origin. -/

variable {origin : DB} {outer : Option String}

theorem save_live (on : s.enabled = true) (auto : s.tx = none)
    (zero : s.current.counters = {}) (clean : Valid edges s.current.db) (name : String) :
    Live edges s.force s.current.db (some name) (s.save name) :=
  Proofs.SQLite.Relational.ForeignKey.Savepoint.save_live on auto zero clean name

theorem begin_live (on : s.enabled = true) (begun : s.beginTx = some t)
    (zero : s.current.counters = {}) (clean : Valid edges s.current.db) :
    Live edges s.force s.current.db none t :=
  Proofs.SQLite.Relational.ForeignKey.Savepoint.begin_live on begun zero clean

/-- Full rollback restores the original rows and clears the stack, override and counters. -/
theorem full_rollback (h : Live edges force origin outer s) :
    s.rollback = some (s.finish origin) ∧ Closed edges (s.finish origin) :=
  Proofs.SQLite.Relational.ForeignKey.Savepoint.full_rollback h

/-- A nested match shadows the transaction savepoint. See `nested_hit`. -/
theorem outer_hit (tx : Transaction DB) (ht : s.tx = some tx) (name : String)
    (root : tx.outerName = some name) (unshadowed : ∀ x ∈ tx.nested, x.1 ≠ name) :
    s.release name = s.commit ∧
    s.rollbackTo name = some { s with
      current := { db := tx.origin }
      tx := some { tx with nested := [] } } :=
  Proofs.SQLite.Relational.ForeignKey.Savepoint.outer_hit tx ht name root unshadowed

/-- For an unshadowed transaction savepoint, the retry policy either
finishes with the current rows or retains the entire input. -/
theorem outer_attempt (e : Engine DB Op) (on : s.enabled = true)
    (tx : Transaction DB) (ht : s.tx = some tx) (name : String)
    (root : tx.outerName = some name) (unshadowed : ∀ x ∈ tx.nested, x.1 ≠ name) :
    (advance e s (.release name)).toOption.getD s =
      if s.current.counters.pending = 0 then s.finish s.current.db else s :=
  Proofs.SQLite.Relational.ForeignKey.Savepoint.outer_attempt e on tx ht name root unshadowed

/-- Exactly the modeled FK refusal, distinct from an absent name or excluded operation. -/
theorem deferred_iff (e : Engine DB Op) (h : Live e.edges force origin outer s)
    (tx : Transaction DB) (ht : s.tx = some tx) (name : String) :
    advance e s (.release name) = .error .deferred ↔
      tx.outerName = some name ∧ (∀ x ∈ tx.nested, x.1 ≠ name) ∧ ¬ Valid e.edges s.current.db :=
  Proofs.SQLite.Relational.ForeignKey.Savepoint.deferred_iff e h tx ht name

theorem advance_preserves (e : Engine DB Op) (h : Live e.edges force origin outer s)
    (cmd : Command Op) (ok : advance e s cmd = .ok t) :
    Live e.edges force origin outer t ∨ Closed e.edges t :=
  Proofs.SQLite.Relational.ForeignKey.Savepoint.advance_preserves e h cmd ok

/-- The client retains the exact input on modeled refusal. This covers retry
after an FK-blocked release. Further commands after closure are outside
the profile. Storage failures are not modeled. -/
theorem attempts_preserve (e : Engine DB Op) (cmds : List (Command Op))
    (h : Live e.edges force origin outer s ∨ Closed e.edges s) :
    let t := cmds.foldl (fun u cmd => (advance e u cmd).toOption.getD u) s
    Live e.edges force origin outer t ∨ Closed e.edges t :=
  Proofs.SQLite.Relational.ForeignKey.Savepoint.attempts_preserve e cmds h

theorem closed_valid (h : Closed edges s) : Valid edges s.current.db :=
  (tracks_initial edges _).mp h.2.2.2.2

end Silmaril.SQLite.Relational.ForeignKey.Savepoint
