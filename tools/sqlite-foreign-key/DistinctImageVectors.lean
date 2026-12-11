module

public meta import Silmaril.Formats.Sqlite.Schema.DistinctForeignKeyImage.Restart.Defs
public meta import Lean.Data.Json

/-! Immutable SQLite serializations on stdin. All edits are modeled. -/

meta section

open Silmaril.Formats.Sqlite.Schema.DistinctForeignKeyImage
open Silmaril.SQLite.Relational.ForeignKey IntegerWrites
open Lean (Json toJson)

private def reports (a : Profile) (db : Distinct.Store) : Except String (List Diagnostic) := do
  let some p := a.reports db .p | throw "unresolved p"
  let some q := a.reports db .q | throw "unresolved q"
  return p ++ q

private def state (a : Profile) (db : Distinct.Store) : Except String Json := do
  let ids (n : Distinct.Name) := (db.atParent n).rows.map fun r => (show Int64 from r.rowId).toInt
  let cs := db.c.rows.map fun r =>
    ((show Int64 from r.rowId).toInt, (model.asRowId (r.get 0)).map Int64.toInt)
  let bad ← reports a db
  return Json.mkObj [
    ("p", toJson (ids .p)), ("q", toJson (ids .q)), ("c", toJson cs),
    ("bad", toJson (bad.map fun r => [toJson r.table, toJson (r.rowId.map Int64.toInt),
      toJson r.parent, toJson r.fkId]))]

private def restart (a : Profile) (db : Distinct.Store) : Except String Json := do
  let start := Restart.closed db
  -- Independent admission controls, never successors assigned to engine errors.
  for counters in [({ declared := 1 } : Counters), { declared := 1, forced := -1 }] do
    if (Restart.begin? a { start with current := { db, counters } }).isSome then
      throw "admitted nonzero counters"
  let some tx := Restart.begin? a start | return toJson "untracked origin"
  let e := Distinct.engine a.timing
  let keep := Distinct.Op.insertChild 70 (some 7)
  let marked ← (e.write tx keep).mapError reprStr
  match e.write marked (.insertChild 77 (some 99)) with
  | .error .foreignKey => pure ()
  | _ => throw "expected mixed refusal"
  -- A separate history with an actual successor. Only the deferred parent is missing.
  let debt ← (e.write tx (.insertChild 71 (some (if a.pDeferred then 9 else 8)))).mapError reprStr
  unless debt.current.counters == { declared := 1 } && debt.commit.isNone do
    throw "expected deferred commit refusal"
  let some closed := debt.rollback | throw "ROLLBACK"
  let some again := Restart.begin? a closed | throw "clean restart"
  let next ← (e.write again keep).mapError reprStr
  let some committed := next.commit | throw "fresh COMMIT"
  return Json.mkObj [("marked", ← state a marked.current.db), ("debt", ← state a debt.current.db),
    ("restored", ← state a closed.current.db), ("committed", ← state a committed.current.db)]

private def observe (recovery : Bool) (file : Silmaril.Formats.Bytes) : Except String Json := do
  let s ← (Silmaril.Formats.Sqlite.Integrity.WholeImage.read file).mapError reprStr
  let some b := inspect? s | return toJson "profile refusal"
  if recovery then return ← restart b.profile b.db
  let a := b.profile
  let start : Connection Distinct.Store := { current := { db := b.db }, enabled := true }
  let some tx := start.beginTx | throw "BEGIN"
  let mut probes := #[]
  if (← reports a b.db).isEmpty then
    -- 9 exists only in q, 8 only in p, and 7 in both.
    let ops := [Distinct.Op.insertChild 77 (some 9), .insertChild 77 (some 8),
      .insertChild 77 (some 99), .parent "p" (.change 7 none), .parent "q" (.change 7 none),
      .insertChild 77 (some 7)]
    for op in ops do
      match b.engine.write tx op with
      | .ok t =>
        probes := probes.push (Json.mkObj [
          ("state", ← state a t.current.db), ("commit", toJson t.commit.isSome)])
      | .error .foreignKey => probes := probes.push (toJson "fk refusal")
      | .error e => throw (reprStr e)
  return Json.mkObj [
    ("sources", toJson b.catalog.sources),
    ("roots", toJson [b.catalog.c.2.assembly.root, b.catalog.p.2.assembly.root, b.catalog.q.2.assembly.root]),
    ("declarations", toJson (a.declarations.map fun (_, d) => (d.parentTable, d.policy.deferred))),
    ("ids", toJson [a.fkid .p, a.fkid .q]),
    ("state", ← state a b.db), ("probes", toJson probes)]

public def main (args : List String) : IO Unit := do
  unless args.isEmpty || args == ["--restart"] do throw (IO.userError "expected --restart or no arguments")
  let stdin ← IO.getStdin
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let bytes : Array Nat ← IO.ofExcept (Json.parse line >>= Lean.fromJson?)
    unless bytes.all (· < 256) do throw (IO.userError "invalid byte")
    let result ← IO.ofExcept (observe (!args.isEmpty) ⟨⟨bytes.map Nat.toUInt8⟩⟩)
    IO.println result.compress
