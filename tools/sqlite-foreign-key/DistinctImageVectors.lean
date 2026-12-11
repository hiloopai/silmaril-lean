module

public meta import Silmaril.Formats.Sqlite.Schema.DistinctForeignKeyImage.Autocommit.Defs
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

private def observe (file : Silmaril.Formats.Bytes) : Except String Json := do
  let s ← (Silmaril.Formats.Sqlite.Integrity.WholeImage.read file).mapError reprStr
  let some b := inspect? s | return toJson "profile refusal"
  let a := b.profile
  let start : Connection Distinct.Store := { current := { db := b.db }, enabled := true }
  let some tx := start.beginTx | throw "BEGIN"
  let mut probes := #[]
  let mut auto := #[]
  if (← reports a b.db).isEmpty then
    let some edges := a.declaredEdges? | throw "unresolved catalog"
    for key in [8, 7] do
      let op := Distinct.Op.insertChild 77 (some key)
      let .ok x := Distinct.generate b.db op | throw "local refusal"
      let outcome ← match b.engine.write start op with
        | .error .foreignKey => pure (toJson "fk refusal")
        | .error e => throw (reprStr e)
        | .ok t => do
          unless t.enabled && !t.force && t.tx.isNone && t.current.counters == {} do
            throw "unfinished autocommit"
          state a t.current.db
      auto := auto.push (Json.mkObj [
        ("edges", toJson (edges.map fun e => (e.deferred, e.count x.after))),
        ("result", outcome)])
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
    ("state", ← state a b.db), ("probes", toJson probes), ("auto", toJson auto)]

public def main : IO Unit := do
  let stdin ← IO.getStdin
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let bytes : Array Nat ← IO.ofExcept (Json.parse line >>= Lean.fromJson?)
    unless bytes.all (· < 256) do throw (IO.userError "invalid byte")
    let result ← IO.ofExcept (observe ⟨⟨bytes.map Nat.toUInt8⟩⟩)
    IO.println result.compress
