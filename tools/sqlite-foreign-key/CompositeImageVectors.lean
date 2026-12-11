module

public meta import Silmaril.Formats.Sqlite.Schema.CompositeForeignKeyImage.Defs
public meta import Lean.Data.Json

/-! Read-only observations of immutable SQLite serializations on stdin. -/

meta section

open Silmaril.Formats.Sqlite.Schema.CompositeForeignKeyImage
open Silmaril.Formats.Sqlite.Integrity.WholeImage (read indexData?)
open Silmaril.SQLite.Relational Silmaril.SQLite.Relational.ForeignKey IntegerWrites
open Lean (Json toJson)

private def rows {par : Bool} (rs : List (TableRow model (Composite.schema par))) : Json :=
  toJson (rs.map fun r =>
    let tuple := Composite.values r
    [some (show Int64 from r.rowId).toInt, tuple.1.map Int64.toInt, tuple.2.map Int64.toInt])

private def observe (file : Silmaril.Formats.Bytes) : Except String Json := do
  let s ← (read file).mapError reprStr
  let some b := inspect? s | do
    let some k := catalog? s | return toJson "catalog refusal"
    let some db := store? k | throw "unexpected population refusal"
    let some i := indexData? k.idx.2.assembly autoindex | throw "unexpected index projection refusal"
    unless i.entries.length == db.p.rows.length && decide (i.entries.Pairwise (· < ·)) &&
        !decide (i.entries.Perm (db.p.rows.map parentEntry)) do
      throw "expected sorted, same-length index with wrong contents"
    return toJson "index mismatch"
  let k := b.catalog
  let pairs := Composite.pairs k.rev
  let some count := checkedCount sem pairs b.db.c.rows b.db.p.rows | throw "unsupported comparison"
  let some diag := diagnostics model sem (Composite.snapshot b.db) [] "c" b.db.c
    (explicit (Composite.fk k.rev)) 0 | throw "unresolved key"
  unless diag.map (·.rowId) == b.violations.map some do throw "diagnostic disagreement"
  return Json.mkObj [
    ("sources", toJson (sources k.rev)),
    ("roots", toJson [k.c.2.assembly.root, k.p.2.assembly.root, k.idx.2.assembly.root]),
    ("pairs", toJson (pairs.map fun ij => (Composite.child.name ij.1, Composite.parent.name ij.2))),
    ("c", rows b.db.c.rows), ("p", rows b.db.p.rows),
    ("index", toJson (b.index.entries.map fun e => e.map fun v => (show Option Int from v))),
    ("interior", toJson (k.idx.2.assembly.tree.pagesEvidence.any (·.kind.isInterior))),
    ("bad", toJson (diag.map fun r => [toJson r.table, toJson (r.rowId.map Int64.toInt),
      toJson r.parent, toJson r.fkId])),
    ("count", toJson count)]

public def main : IO Unit := do
  let stdin ← IO.getStdin
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let bytes : Array Nat ← IO.ofExcept (Json.parse line >>= Lean.fromJson?)
    unless bytes.all (· < 256) do throw (IO.userError "invalid byte")
    let result ← IO.ofExcept (observe ⟨⟨bytes.map Nat.toUInt8⟩⟩)
    IO.println result.compress
