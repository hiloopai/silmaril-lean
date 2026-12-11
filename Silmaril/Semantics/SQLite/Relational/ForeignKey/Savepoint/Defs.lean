module

public import Silmaril.Semantics.SQLite.Relational.ForeignKey.IntegerWrites.Engine

/-! Savepoints in a fixed catalog. All row writes go through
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
must track its own database, including any pending violations.
The default root condition describes an explicit BEGIN. -/
structure Tracked (edges : List (Edge DB)) (force : Bool) (s : Connection DB)
    (root : DB → Option String → Prop := fun _ name => name = none) : Prop where
  enabled : s.enabled = true
  mode : s.force = force
  current : Tracks edges s.current.counters s.current.db
  nested : ∃ t, s.tx = some t ∧ root t.origin t.outerName ∧ Saved edges t.nested

inductive Command (Op : Type) where
  | write (op : Op)
  | save (name : String)
  | rollbackTo (name : String)
  | release (name : String)

inductive Failure where
  | outsideProfile
  | missing (name : String)
  | deferred
  | write (error : IntegerWrites.Refusal)
  deriving DecidableEq, Repr

/-- An open transaction with a known clean origin. SQLite clears the
counters on full rollback, so tracking the current rows alone is insufficient. -/
abbrev Live (edges : List (Edge DB)) (force : Bool) (origin : DB) (outer : Option String)
    (s : Connection DB) : Prop :=
  Tracked edges force s (fun d n => d = origin ∧ n = outer ∧ Tracks edges {} d)

/-- A successful end of the transaction, with no override or outstanding debt. -/
def Closed (edges : List (Edge DB)) (s : Connection DB) : Prop :=
  s.enabled = true ∧ s.tx = none ∧ s.force = false ∧
    s.current.counters = {} ∧ Tracks edges {} s.current.db

/-- Accept either kind of open transaction. Only a failed release of
the transaction savepoint can report deferred debt. Storage errors and
active statements are outside this interface. -/
def advance (e : Engine DB Op) (s : Connection DB) (cmd : Command Op) :
    Except Failure (Connection DB) :=
  if s.enabled && s.tx.isSome then
    match cmd with
    | .write op => (e.write s op).mapError Failure.write
    | .save n => .ok (s.save n)
    | .rollbackTo n => (s.rollbackTo n).elim (.error (.missing n)) .ok
    | .release n =>
      let err := if s.tx.bind Transaction.outerName == some n then .deferred else .missing n
      (s.release n).elim (.error err) .ok
  else .error .outsideProfile

/-- Autocommit, transaction savepoints and disabled enforcement are
outside this profile. A missing nested name is an actual control error. -/
def step (e : Engine DB Op) (s : Connection DB) (cmd : Command Op) :
    Except Failure (Connection DB) :=
  if s.enabled && s.tx.any (fun t => t.outerName.isNone) then
    advance e s cmd
  else .error .outsideProfile

/-- On failure stop at the rejected command. Clients that want to retry
may use step and retain its input. No failed command supplies a successor. -/
def run (e : Engine DB Op) (s : Connection DB) (commands : List (Command Op)) :
    Except Failure (Connection DB) :=
  commands.foldlM (step e) s

end Silmaril.SQLite.Relational.ForeignKey.Savepoint
