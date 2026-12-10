module

meta import Silmaril.Semantics.SQLite.Relational.ForeignKey.IntegerWrites.Generate
meta import Lean.Data.Json

/-! Observations of actual generated writes. Failed statements and failed
commits retain the input for further commands. -/

meta section

open Silmaril.SQLite.Relational
open Silmaril.SQLite.Relational.ForeignKey
open Silmaril.SQLite.Relational.ForeignKey.IntegerWrites
open Lean (Json toJson)

inductive Command where
  | put (op : Op)
  | beginTx | commit | save | rollbackTo | release
  | force (on : Bool)

def step (cfg : Config) (s : Connection Store) : Command → Except Refusal (Connection Store)
  | .put op => write cfg s op
  | .beginTx => s.beginTx.elim (.error .unsupported) .ok
  | .commit => s.commit.elim (.error .foreignKey) .ok
  | .save => .ok (s.save "point")
  | .rollbackTo => (s.rollbackTo "point").elim (.error .unsupported) .ok
  | .release => (s.release "point").elim (.error .foreignKey) .ok
  | .force on => .ok (s.deferForeignKeys on)

def status : Except Refusal (Connection Store) → String
  | .ok _ => "ok"
  | .error .foreignKey => "fk"
  | .error .restricted => "restrict"
  | .error .localConstraint => "local"
  | .error .unsupported => "unsupported"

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

def trace (cfg : Config) (ops : List Command) : List Json := Id.run do
  let mut s : Connection Store := { current := { db := Store.empty }, enabled := true }
  let mut observations := []
  for op in ops do
    let x := step cfg s op
    s := x.toOption.getD s
    observations := observe s (status x) :: observations
  return observations.reverse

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
    .beginTx, .force force, .save,
    .put (.updateParent 7 (.integer 7)), .put (.updateParent 7 (.integer 9)),
    .put (.insertChild 1 .null), .put (.deleteChild 90), .put op,
    .rollbackTo, .release, .put op, .commit]

def repairTrace : List Json :=
  trace { policy := { deferred := true } } [
    .put (.insertChild 1 (.integer 7)), .beginTx,
    .put (.insertChild 1 (.integer 7)), .put (.insertChild 2 (.integer 7)),
    .commit, .put (.updateChild 1 .null), .put (.deleteChild 2),
    .put (.updateChild 1 (.integer (-9))), .commit, .put (.insertParent (.integer (-9))),
    .commit, .put (.updateChild 1 (.integer 42))]

#eval IO.println (toJson (actionTraces ++ [repairTrace])).compress
