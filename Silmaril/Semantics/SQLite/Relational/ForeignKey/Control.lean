module

public import Silmaril.Semantics.Relational.ForeignKey.Thms

/-! FK checks at SQLite statement and transaction boundaries. The inputs are
successful candidate edits and signed counter events. A rejected boundary has
no successor (the caller retains the input state). -/

@[expose] public section

namespace Silmaril.SQLite.Relational.ForeignKey

open Silmaril.Relational.ForeignKey (Change Edge total changes)

structure Counters where
  immediate : Int := 0
  declared : Int := 0
  forced : Int := 0
  deriving DecidableEq, Repr

def Counters.pending (k : Counters) : Int := k.declared + k.forced

def Counters.add (force : Bool) (k : Counters) (event : Change) : Counters :=
  if event.deferred then { k with declared := k.declared + event.delta }
  else if force then { k with forced := k.forced + event.delta }
  else { k with immediate := k.immediate + event.delta }

/-- End of an explicit-transaction statement. Immediate counts start at zero. -/
def account (enabled force : Bool) (k : Counters) (events : List Change) : Option Counters :=
  let next := if enabled then events.foldl (Counters.add force) k else k
  if next.immediate = 0 then some next else none

variable {DB : Type}

/-- A proof obligation about a particular history, never a connection invariant. -/
def Tracks (edges : List (Edge DB)) (k : Counters) (d : DB) : Prop :=
  k.immediate = 0 ∧ k.pending = total edges d

structure Frame (DB : Type) where
  db : DB
  counters : Counters := {}

structure Transaction (DB : Type) where
  origin : DB
  outerName : Option String
  nested : List (String × Frame DB) := []

/-- Full FK + trigger build only. The initial flag comes from the build or
connection setup. Savepoint names are normalized before this interface. -/
structure Connection (DB : Type) where
  current : Frame DB
  enabled : Bool
  force : Bool := false
  tx : Option (Transaction DB) := none

namespace Connection

variable (s : Connection DB)

def foreignKeys (on : Bool) : Connection DB :=
  if s.tx.isSome then s else { s with enabled := on }

/-- In 3.54.1 an OFF assignment clears both deferred counters, even if
defer_foreign_keys was already off. Saved frames are unaffected. -/
def deferForeignKeys (on : Bool) : Connection DB :=
  if on then { s with force := true }
  else { s with force := false, current := { db := s.current.db } }

def beginTx : Option (Connection DB) :=
  if s.tx.isSome then none
  else some { s with tx := some { origin := s.current.db, outerName := none } }

def save (name : String) : Connection DB :=
  match s.tx with
  | none => { s with tx := some { origin := s.current.db, outerName := some name } }
  | some t => { s with tx := some { t with nested := (name, s.current) :: t.nested } }

def finish (db : DB) : Connection DB :=
  { current := { db }, enabled := s.enabled }

def commit : Option (Connection DB) :=
  if s.tx.isSome && s.current.counters.pending == 0 then some (s.finish s.current.db)
  else none

def rollback : Option (Connection DB) :=
  s.tx.map fun t => s.finish t.origin

/-- RELEASE pops through the newest matching name. Only a transaction
savepoint opened in autocommit mode has the commit gate. -/
def release (name : String) : Option (Connection DB) := do
  let t ← s.tx
  match t.nested.dropWhile (fun entry => entry.1 != name) with
  | _ :: rest => some { s with tx := some { t with nested := rest } }
  | [] => if t.outerName == some name then s.commit else none

def rollbackTo (name : String) : Option (Connection DB) := do
  let t ← s.tx
  match t.nested.dropWhile (fun entry => entry.1 != name) with
  | saved@((_, frame) :: _) => some { s with current := frame, tx := some { t with nested := saved } }
  | [] =>
    if t.outerName == some name then
      some { s with current := { db := t.origin }, tx := some { t with nested := [] } }
    else none

/-- FK gate for one completed write. In autocommit mode both gates apply. -/
def statement (db : DB) (events : List Change) : Option (Connection DB) := do
  let counters ← account s.enabled s.force s.current.counters events
  if s.tx.isSome then some { s with current := ⟨db, counters⟩ }
  else if counters.pending == 0 then some (s.finish db)
  else none

end Connection

inductive Action where
  | noAction | restrict | cascade | setNull | setDefault
  deriving DecidableEq, Repr

structure Policy where
  deferred : Bool := false
  onDelete : Action := .noAction
  onUpdate : Action := .noAction

inductive Effect (KeyValue : Type) where
  | keep | delete | assign (key : KeyValue)
  deriving DecidableEq, Repr

/-- For each child referencing the old key, on deletion or a key-changing
update. Keys are tuples in FK order. Assignments still undergo ordinary
write checks and can create further FK obligations. -/
def effect {K : Type} (policy : Policy) (force : Bool) (replacement : Option K)
    (nullKey defaultKey : K) : Option (Effect K) :=
  match if replacement.isSome then policy.onUpdate else policy.onDelete with
  | .noAction => some .keep
  | .restrict => if force then some .keep else none
  | .cascade => some (replacement.elim .delete .assign)
  | .setNull => some (.assign nullKey)
  | .setDefault => some (.assign defaultKey)

/-- Delete has no replacement. For updates, the caller tests old vs new
parent keys with NULL-safe equality under the parent comparison. -/
def actionFor {C P I K : Type} (r : Silmaril.Relational.ForeignKey.Relation C P I)
    (policy : Policy) (enabled force : Bool) (c : C) (old : P) (replacement : Option K)
    (changed : Bool) (nullKey defaultKey : K) : Option (Effect K) :=
  if enabled && (replacement.isNone || changed) && r.references c old then
    effect policy force replacement nullKey defaultKey
  else some .keep

/-- A row editor applies a local edit and supplies the ordered induced writes.
It must implement target selection, effect, and local checks. The budget bounds
nesting, not sibling count. recursive_triggers does not gate FK actions. -/
def runEdits {Edit : Type} (edit : DB → Edit → Option (DB × List Edit)) :
    Nat → DB → Edit → Option DB
  | 0, db, op => do
    let (next, induced) ← edit db op
    if induced.isEmpty then some next else none
  | fuel + 1, db, op => do
    let (next, induced) ← edit db op
    induced.foldlM (runEdits edit fuel) next

/-- Reference transition on a fixed resolved catalog. The editor receives
the connection flags so it can bypass actions when enforcement is off. -/
def Enforced {Edit : Type} (edges : List (Edge DB))
    (edit : Bool → Bool → DB → Edit → Option (DB × List Edit)) (depth : Nat)
    (s : Connection DB) (op : Edit) (t : Connection DB) : Prop :=
  ∃ d, runEdits (edit s.enabled s.force) depth s.current.db op = some d ∧
    s.statement d (changes edges s.current.db d) = some t

/-- Accepted writes in a fixed catalog with enforcement enabled. Resets,
DDL, and control statements that can invalidate tracking are excluded. -/
inductive Writes {Edit : Type} (edges : List (Edge DB))
    (edit : Bool → Bool → DB → Edit → Option (DB × List Edit)) (depth : Nat) :
    Connection DB → Connection DB → Prop
  | nil (s) : Writes edges edit depth s s
  | step {s t u op} : Writes edges edit depth s t → t.enabled = true →
      Enforced edges edit depth t op u → Writes edges edit depth s u

end Silmaril.SQLite.Relational.ForeignKey
