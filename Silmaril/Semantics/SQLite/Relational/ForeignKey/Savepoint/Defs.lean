module

public import Silmaril.Semantics.SQLite.Relational.ForeignKey.IntegerWrites.Engine

/-! Nested savepoints in an explicit transaction. All row writes go through
the existing engine. The catalog, enforcement flag and deferral mode stay
fixed. Names must already be normalized. -/

@[expose] public section

namespace Silmaril.SQLite.Relational.ForeignKey.Savepoint

open Silmaril.Relational.ForeignKey (Edge)
open IntegerWrites (Engine)

variable {DB Op : Type}

def Saved (edges : List (Edge DB)) (entries : List (String × Frame DB)) : Prop :=
  ∀ entry ∈ entries, Tracks edges entry.2.counters entry.2.db

/-- A successful rollback can recover any retained frame. Each frame
must track its own database, including any pending violations. -/
structure Tracked (edges : List (Edge DB)) (force : Bool) (s : Connection DB) : Prop where
  enabled : s.enabled = true
  mode : s.force = force
  current : Tracks edges s.current.counters s.current.db
  nested : ∃ t, s.tx = some t ∧ t.outerName = none ∧ Saved edges t.nested

inductive Command (Op : Type) where
  | write (op : Op)
  | save (name : String)
  | rollbackTo (name : String)
  | release (name : String)

inductive Failure where
  | outsideProfile
  | missing (name : String)
  | write (error : IntegerWrites.Refusal)
  deriving DecidableEq, Repr

/-- Autocommit, transaction savepoints and disabled enforcement are
outside this profile. A missing nested name is an actual control error. -/
def step (e : Engine DB Op) (s : Connection DB) (cmd : Command Op) :
    Except Failure (Connection DB) :=
  if s.enabled && s.tx.any (fun t => t.outerName.isNone) then
    match cmd with
    | .write op => (e.write s op).mapError Failure.write
    | .save n => .ok (s.save n)
    | .rollbackTo n => (s.rollbackTo n).elim (.error (.missing n)) .ok
    | .release n => (s.release n).elim (.error (.missing n)) .ok
  else .error .outsideProfile

/-- On failure stop at the rejected command. Clients that want to retry
may use step and retain its input. No failed command supplies a successor. -/
def run (e : Engine DB Op) (s : Connection DB) (commands : List (Command Op)) :
    Except Failure (Connection DB) :=
  commands.foldlM (step e) s

end Silmaril.SQLite.Relational.ForeignKey.Savepoint
