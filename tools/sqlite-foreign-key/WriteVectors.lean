module

meta import Silmaril.Semantics.SQLite.Relational.ForeignKey.IntegerWrites.Generate
meta import Silmaril.Semantics.SQLite.Relational.ForeignKey.IntegerWrites.Composite.Generate
meta import Silmaril.Semantics.SQLite.Relational.ForeignKey.Savepoint.Defs
meta import Silmaril.Semantics.SQLite.Relational.ForeignKey.IntegerWrites.Distinct.Defs
meta import Silmaril.Semantics.SQLite.Relational.ForeignKey.IntegerWrites.Cascade.Defs
meta import Lean.Data.Json

/-! Observations of actual generated writes. Failed statements and failed
commits retain the input for further commands. -/

meta section

open Silmaril.SQLite.Relational
open Silmaril.SQLite.Relational.ForeignKey
open Silmaril.SQLite.Relational.ForeignKey.IntegerWrites
open Lean (Json toJson)

inductive Command (Op : Type) where
  | put (op : Op)
  | beginTx | commit | rollback
  | openSave (name : String)
  | nested (cmd : Savepoint.Command Op)
  | force (on : Bool)

def step {D O : Type} (e : Engine D O) (s : Connection D) :
    Command O → Except Savepoint.Failure (Connection D)
  | .put op =>
    if s.tx.isSome then Savepoint.advance e s (.write op)
    else (e.write s op).mapError .write
  | .nested cmd => Savepoint.advance e s cmd
  | .beginTx => s.beginTx.elim (.error .outsideProfile) .ok
  | .openSave name => if s.tx.isNone then .ok (s.save name) else .error .outsideProfile
  | .commit => if s.tx.isSome then s.commit.elim (.error .deferred) .ok else .error .outsideProfile
  | .rollback => s.rollback.elim (.error .outsideProfile) .ok
  | .force on => .ok (s.deferForeignKeys on)

def status {D : Type} : Except Savepoint.Failure (Connection D) → String
  | .ok _ => "ok"
  | .error .deferred | .error (.write .foreignKey) => "fk"
  | .error (.write .depthLimit) => "depth"
  | .error (.write .restricted) => "restrict"
  | .error (.write .localConstraint) => "local"
  | .error (.write .unsupported) => "unsupported"
  | .error (.missing name) => "missing " ++ name
  | .error .outsideProfile => "outsideProfile"

def observe (s : Connection Store) (result : String) : Json :=
  let d := s.current.db
  let parents := d.p.rows.map fun p => (show Int64 from p.rowId).toInt
  let children := d.c.rows.map fun c =>
    ((show Int64 from c.rowId).toInt, ((model.asRowId (c.get 0)).map Int64.toInt))
  let bad := (rel.violations d.c.rows d.p.rows).map fun c => (show Int64 from c.rowId).toInt
  Json.mkObj [
    ("status", toJson result), ("tx", toJson s.tx.isSome), ("force", toJson s.force),
    ("p", toJson (parents.mergeSort (· ≤ ·))),
    ("c", toJson (children.mergeSort fun a b => a.1 ≤ b.1)),
    ("bad", toJson (bad.mergeSort (· ≤ ·))), ("pending", toJson s.current.counters.pending)]

def runTrace {D O : Type} (e : Engine D O) (db : D) (view : Connection D → String → Json)
    (ops : List (Command O)) (enabled : Bool := true) : List Json := Id.run do
  let mut s : Connection D := { current := { db }, enabled }
  let mut observations := []
  for op in ops do
    let x := step e s op
    s := x.toOption.getD s
    observations := view s (status x) :: observations
  return observations.reverse

def trace (cfg : Config) (ops : List (Command Op)) :=
  runTrace (engine cfg) Store.empty observe ops

def actionTraces : List (List Json) := do
  let a ← [Action.noAction, .restrict, .cascade, .setNull, .setDefault]
  let deferred ← [false, true]
  let force ← [false, true]
  let update ← [false, true]
  let cfg := { policy := ⟨deferred, a, a⟩, defaultKey := some 9 : Config }
  let op := if update then Op.updateParent 7 (.integer 8) else .deleteParent 7
  return trace cfg [
    .put (.insertParent (.integer 7)), .put (.insertParent (.integer 9)),
    .put (.insertChild 1 (.integer 7)), .put (.insertChild 2 (.integer 7)),
    .put (.insertChild 3 .null), .put (.insertChild 4 (.integer 9)),
    .beginTx, .force force, .nested (.save "point"),
    .put (.updateParent 7 (.integer 7)), .put (.updateParent 7 (.integer 9)),
    .put (.insertChild 1 .null), .put (.deleteChild 90), .put op,
    .nested (.rollbackTo "point"), .nested (.release "point"), .put op, .commit]

def repairTrace : List Json :=
  trace { policy := { deferred := true } } [
    .put (.insertChild 1 (.integer 7)), .beginTx,
    .put (.insertChild 1 (.integer 7)), .put (.insertChild 2 (.integer 7)),
    .commit, .put (.updateChild 1 .null), .put (.deleteChild 2),
    .put (.updateChild 1 (.integer (-9))), .commit, .put (.insertParent (.integer (-9))),
    .commit, .put (.updateChild 1 (.integer 42))]

namespace TwoKeys

def rows (parent : Bool) (rs : List (TableRow model (Composite.schema parent))) : Json :=
  let xs := rs.map fun r =>
    let (a, b) := Composite.values r
    ((show Int64 from r.rowId).toInt, a.map Int64.toInt, b.map Int64.toInt)
  toJson (xs.mergeSort fun x y => x.1 ≤ y.1)

def observe (s : Connection Composite.Store) (result : String) : Json :=
  let d := s.current.db
  let bad (rev : Bool) := ((Composite.rel rev).violations d.c.rows d.p.rows).map fun c =>
    (show Int64 from c.rowId).toInt
  Json.mkObj [
    ("status", toJson result), ("tx", toJson s.tx.isSome), ("force", toJson s.force),
    ("p", rows true d.p.rows), ("c", rows false d.c.rows),
    ("bad", toJson [((bad true).mergeSort (· ≤ ·)), ((bad false).mergeSort (· ≤ ·))]),
    ("pending", toJson s.current.counters.pending),
    ("counters", toJson [s.current.counters.immediate, s.current.counters.declared,
      s.current.counters.forced])]

def trace (cfg : Composite.Config) (ops : List (Command Composite.Op)) :=
  runTrace (Composite.engine cfg) Composite.empty observe ops

def k (a b : Int64) : Composite.Tuple := (some a, some b)

def actions : List (List Json) := do
  let a ← [Action.noAction, .restrict, .cascade, .setNull, .setDefault]
  let first ← [false, true]
  let second ← [false, true]
  let force ← [false, true]
  let update ← [false, true]
  let cfg : Composite.Config :=
    ⟨⟨first, a, a⟩, { deferred := second }, k 9 9⟩
  let op := Composite.Op.changeParent 1 (if update then some (k 3 4) else none)
  return trace cfg [
    .put (.insertParent 1 (k 1 2)), .put (.insertParent 2 (k 2 1)),
    .put (.insertParent 3 (k 9 9)), .put (.insertParent 4 (none, some 4)),
    .put (.insertParent 5 (none, some 4)), .put (.insertParent 6 (k 1 2)),
    .put (.insertChild 1 (k 2 1)), .put (.insertChild 2 (k 2 1)),
    .put (.insertChild 3 (none, some 2)), .put (.insertChild 4 (some 5, none)),
    .beginTx, .force force, .nested (.save "point"), .put op,
    .nested (.rollbackTo "point"), .nested (.release "point"), .put op, .commit]

def transfer (force : Bool) : List Json :=
  trace { passive := { deferred := true } } [
    .beginTx, .force force, .put (.insertParent 1 (k 1 2)), .put (.insertChild 1 (k 2 1)),
    .put (.changeChild 1 (some (k 1 2))), .commit, .put (.insertParent 2 (k 2 1)), .commit]

/-- Both FKs initially point to the very same parent. -/
def sameParent : List Json :=
  trace { active := { onDelete := .cascade, onUpdate := .cascade }, passive := { deferred := true } } [
    .put (.insertParent 1 (k 1 1)), .put (.insertChild 1 (k 1 1)),
    .beginTx, .put (.changeParent 1 (some (k 1 2))), .commit,
    .put (.changeParent 1 none), .commit]

/-- Two snapshots of the same name. In forced mode the newer one has
both kinds of debt. Deleting child 1 then leaves only forced debt. -/
def nested (force : Bool) : List Json :=
  trace { passive := { deferred := true } } ([
    .beginTx, .force force, .put (.insertParent 1 (k 1 2)), .put (.insertChild 1 (k 2 1)),
    .nested (.save "a"), .put (.insertChild 2 (k 1 2)), .nested (.save "a"),
    .put (.insertParent 2 (k 2 1)), .nested (.save "b"), .nested (.rollbackTo "a"),
    .nested (.release "b"), .commit] ++
    (if force then [.put (.changeChild 1 none), .commit] else []) ++ [
    .nested (.release "a"), .nested (.rollbackTo "a"), .nested (.rollbackTo "a"),
    .nested (.save "b"), .nested (.release "a"), .nested (.rollbackTo "b"),
    .nested (.rollbackTo "a"), .put (.insertParent 2 (k 2 1)), .commit])

/-- RELEASE first hits a shadowing nested name. Both attempts at the
transaction savepoint then fail. The newer snapshot b must survive. -/
def outer : List (List Json) := do
  let force ← [false, true]
  let ending ← ([
    [.put (.insertParent 2 (k 2 1)), .nested (.release "root")],
    [.nested (.rollbackTo "root"), .nested (.release "b"), .nested (.release "root")],
    [.rollback]] : List (List (Command Composite.Op)))
  return trace { passive := { deferred := true } } ([
    .put (.insertParent 1 (k 1 2)), .openSave "root", .force force,
    .put (.insertChild 1 (k 2 1)), .nested (.save "root"), .put (.insertChild 2 (k 1 2)),
    .nested (.release "root"), .nested (.save "b"), .put (.insertParent 2 (k 8 9)),
    .nested (.release "root"), .nested (.rollbackTo "b"), .nested (.release "root")] ++ ending ++
    [.beginTx, .nested (.rollbackTo "b"), .nested (.release "root"), .commit])

def rollbackCascade : List Json :=
  trace { active := { onUpdate := .cascade }, passive := { deferred := true } } [
    .put (.insertParent 1 (k 1 1)), .put (.insertChild 1 (k 1 1)), .beginTx,
    .nested (.save "a"), .put (.changeParent 1 (some (k 1 2))), .commit, .rollback]

end TwoKeys

namespace NamedParents

def observe (s : Connection Distinct.Store) (result : String) : Json :=
  let d := s.current.db
  let ids (n : Distinct.Name) := ((d.atParent n).rows.map fun r =>
    (show Int64 from r.rowId).toInt).mergeSort (· ≤ ·)
  let cs := d.c.rows.map fun r =>
    ((show Int64 from r.rowId).toInt, (model.asRowId (r.get 0)).map Int64.toInt)
  let bad (n : Distinct.Name) : Option (List Int) := do
    let rows ← diagnostics model sem d.snapshot [] "c" d.c (explicit (Distinct.key n)) 0
    let rowids ← rows.mapM fun (r : Diagnostic) => r.rowId.map Int64.toInt
    return rowids.mergeSort (· ≤ ·)
  let k := s.current.counters
  Json.mkObj [
    ("status", toJson result), ("tx", toJson s.tx.isSome), ("force", toJson s.force),
    ("p", toJson (ids .p)), ("q", toJson (ids .q)), ("c", toJson (cs.mergeSort fun a b => a.1 ≤ b.1)),
    ("bad", toJson [bad .p, bad .q]), ("counters", toJson [k.immediate, k.declared, k.forced])]

def traces : List (List Json) := do
  let p ← [false, true]
  let q ← [false, true]
  let force ← [false, true]
  let timing : Distinct.Timing := fun n => if n == .p then p else q
  let putParent (n : String) (id : Int64) := Command.put (Distinct.Op.parent n (.insert id))
  return runTrace (Distinct.engine timing) Distinct.empty observe ([
    putParent "p" 7, putParent "q" 9, .put (.insertChild 1 none), .beginTx, .force force,
    .put (.changeChild 1 (some (some 7))), .put (.changeChild 1 (some (some 9))),
    putParent "p" 9, putParent "q" 7, .put (.changeChild 1 (some (some 7))),
    .put (.insertChild 2 (some 7)), .put (.parent "p" (.change 7 none)),
    .put (.parent "q" (.change 7 (some 11))), putParent "p" 11] ++
    (if p || q || force then [.commit] else []) ++ [
    putParent "p" 7, putParent "q" 7, .put (.changeChild 2 none), .commit])

end NamedParents

namespace Chain

def fixture : Option Cascade.Store := do
  let mid (id : Int64) : TableRow model Cascade.middle :=
    TableRow.ofCells id fun _ => ⟨.integer id, rfl⟩
  let row := childRowWith [Cascade.leafKey]
  let p ← CheckedTable.check ([6, 7, 8, 9].map parentRow)
  let m ← CheckedTable.check ([6, 7, 8].map mid)
  let l ← CheckedTable.check [row 1 (some 7), row 2 (some 6), row 3 (some 7),
    row 4 none, row 5 (some 7)]
  return ⟨p, m, l⟩

-- Intermediate recounts need not be zero. Only the completed schedule
-- is submitted to the statement gate.
def stages : Option (List (Nat × Nat)) := do
  let d ← fixture
  let x := Cascade.schedule d true 7
  let root := { d with p := x.root.after }
  let mid := { root with m := x.mid.after }
  return [root, mid, x.after].map fun t => (Cascade.upper.count t, Cascade.lower.count t)

#guard stages == some [(1, 0), (0, 3), (0, 0)]

def observe (s : Connection Cascade.Store) (result : String) : Json :=
  let d := s.current.db
  let ps := d.p.rows.map fun p => (show Int64 from p.rowId).toInt
  let ms := d.m.rows.map fun m => (show Int64 from m.rowId).toInt
  let ls := d.l.rows.map fun l =>
    ((show Int64 from l.rowId).toInt, (model.asRowId (l.get 0)).map Int64.toInt)
  Json.mkObj [
    ("status", toJson result), ("tx", toJson s.tx.isSome), ("force", toJson s.force),
    ("p", toJson (ps.mergeSort (· ≤ ·))), ("m", toJson (ms.mergeSort (· ≤ ·))),
    ("l", toJson (ls.mergeSort fun a b => a.1 ≤ b.1)),
    ("counts", toJson [Cascade.upper.count d, Cascade.lower.count d])]

def traces : Option (List (List Json)) := do
  let d ← fixture
  let enabled := [0, 1, 2].map fun depth =>
    runTrace (Cascade.engine depth) d observe [.beginTx, .put 0, .put 9, .put 8, .put 7, .commit]
  -- Compare the same model with recursive_triggers off and on.
  let off := runTrace (Cascade.engine 0) d observe [.put 7] false
  return enabled ++ enabled ++ [off]

end Chain

#eval IO.println (Json.mkObj [
  ("generated", toJson (actionTraces ++ [repairTrace])),
  ("composite", toJson (TwoKeys.actions ++
    [TwoKeys.transfer false, TwoKeys.transfer true, TwoKeys.sameParent])),
  ("nested", toJson [TwoKeys.nested false, TwoKeys.nested true]),
  ("outer", toJson (TwoKeys.outer ++ [TwoKeys.rollbackCascade])),
  ("distinct", toJson NamedParents.traces),
  ("chain", toJson Chain.traces)]).compress
