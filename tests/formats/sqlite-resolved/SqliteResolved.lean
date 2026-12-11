module
import Batteries.Data.Except
import Lean.Data.Json
import Silmaril.Formats.Sqlite.Integrity.Resolved.Defs

open Lean (Json toJson)
open Silmaril.Formats Silmaril.Formats.Sqlite Silmaril.Formats.Sqlite.Integrity
open Schema.IndexMetadata (Observation)

private def fields (j : Json) : Except String (List Value) := do
  (← j.getArr?).toList.mapM fun
    | .null => pure .null
    | .str s => pure (.text s)
    | other => do
      let n ← other.getInt?
      unless (Int64.ofInt n).toInt == n do throw "integer out of range"
      return .integer (Int64.ofInt n)

private def observations (j : Json) : Except String (List Observation) := do
  (← j.getArr?).toList.mapM fun o => do
    let catalog ← fields (← o.getObjVal? "catalog")
    let summary ← fields (← o.getObjVal? "summary")
    let terms ← (← (← o.getObjVal? "terms").getArr?).toList.mapM fields
    return ⟨catalog, summary, terms⟩

private def describe (e : Resolved.Entry) : Json :=
  let row := e.object.row
  let head := [("name", toJson row.name), ("root", toJson row.rootPage)]
  match e with
  | .table t =>
    let d := Resolved.tableDef t
    Json.mkObj (head ++ [("columns", toJson (t.cols.map (·.name))), ("alias", toJson d.rowidAlias),
      ("required", toJson d.notNull), ("integer", toJson d.integerAffinity)])
  | .index i =>
    let d := Resolved.indexDef i.binding
    Json.mkObj (head ++ [("owner", toJson d.table), ("positions", toJson d.columns),
      ("unique", toJson d.unique)])

private def check (file : Bytes) (obs : List Observation) : IO Json := do
  match Resolved.run file obs .full .unlimited {maxPages := 0} with
  | .error (.checker (.tree 1 (.limit .pageLimit))) => pure ()
  | _ => throw (IO.userError "expected reader exhaustion")
  let once := Resolved.run file obs .full .unlimited
  if let .error why := once then
    unless Resolved.run file obs .quick (.limited 1) == .error why do
      throw (IO.userError "refusal changed across profiles")
    return Json.mkObj [("stop", toJson (reprStr why))]
  let s ← IO.ofExcept ((WholeImage.read file).mapError reprStr)
  let a ← IO.ofExcept ((Resolved.bind s obs).mapError reprStr)
  let c ← IO.ofExcept ((WholeImage.inspect a.schema s).mapError reprStr)
  unless (a.check .full .unlimited).mapError Resolved.Stop.checker == once do
    throw (IO.userError "snapshot and one-shot checks disagree")
  unless a.schema.interp "unknown" == none do throw (IO.userError "extra interpretation")
  let mut result := [("bindings", toJson (a.entries.map describe)),
    ("overflow", toJson (s.claims.chains.flatMap (·.pages)).length),
    ("mapped", toJson s.free.image.header.autoVacuum),
    ("interior", toJson ((s.forest.trees.filter (·.family == .index)).any fun t =>
      t.tree.pagesEvidence.any (·.kind.isInterior)))]
  for (name, p) in [("quick_check", Profile.quick), ("integrity_check", .full)] do
    let budgets := [("all", Report.Budget.unlimited)] ++
      (List.range 4).map fun n => (toString n, .limited n)
    result := (name, Json.mkObj (budgets.map fun (key, b) =>
      (key, toJson (Report.observe p b c.trace).rows))) :: result
  return Json.mkObj result

public def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected fixture path and JSON observations on stdin")
  let obs ← IO.ofExcept ((Json.parse (← (← IO.getStdin).getLine)).bind observations)
  IO.println (← check ⟨← IO.FS.readBinFile path⟩ obs).compress
