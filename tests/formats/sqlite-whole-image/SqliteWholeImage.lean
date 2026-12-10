module
import Lean.Data.Json
import Silmaril.Formats.Sqlite.Integrity.WholeImage.Report

open Silmaril.Formats Silmaril.Formats.Sqlite
open Silmaril.Formats.Sqlite.Integrity

private def schema : Report.Schema where
  interp := fun
    | "CREATE TABLE t(id INTEGER PRIMARY KEY,v INTEGER NOT NULL)" =>
      some (.table ⟨"t", 2, some 0, [1], [1], []⟩)
    | "CREATE TABLE t(id INTEGER PRIMARY KEY,v INTEGER,w INTEGER CHECK(w>0),payload)" =>
      some (.table ⟨"t", 4, some 0, [1,2], [], []⟩)
    | "CREATE INDEX tv ON t(v,v,v,v,v,v,v,v,v,v,v,v,v,v)" =>
      some (.index ⟨"tv", "t", List.replicate 14 1, false⟩)
    | "CREATE INDEX tv ON t(v)" => some (.index ⟨"tv", "t", [1], false⟩)
    | "CREATE INDEX tv ON t(w)" => some (.index ⟨"tv", "t", [2], false⟩)
    | "CREATE UNIQUE INDEX tv ON t(v)" => some (.index ⟨"tv", "t", [1], true⟩)
    | _ => none
  columnNames := fun t => if t.arity = 2 then ["id", "v"] else ["id", "v", "w", "payload"]
  constraints := fun t r =>
    if t.arity = 2 then some true
    else match (r.values[2]? : Option Value) with
      | some .null => some true
      | some (.integer n) => some (n > 0)
      | _ => none

private def reason : WholeImage.Stop → String
  | .tree _ (.limit _) => "limit"
  | .unsupported message => message
  | e => reprStr e

private def views (trace : List Report.Issue) (p : Profile) : Lean.Json :=
  let n := (Report.project p trace).length
  let caps := (List.range (n + 2)).map fun k => (toString k, Report.Budget.limited k)
  Lean.Json.mkObj ((("all", .unlimited) :: caps).map fun (name, b) =>
    let v := Report.observe p b trace
    (name, Lean.Json.mkObj [("rows", Lean.toJson v.rows), ("total", Lean.toJson v.total),
      ("truncated", Lean.toJson v.truncated)]))

private def checkSnapshot (file : Bytes) : Lean.Json :=
  match WholeImage.read file with
  | .error why => Lean.Json.mkObj [("physicalStop", Lean.toJson (reason why))]
  | .ok s =>
    let indexes := s.forest.trees.filter fun t => t.family == .index
    let interiors := (indexes.flatMap (·.tree.pagesEvidence)).filter (·.kind.isInterior)
    let physical := [
      ("pages", Lean.toJson s.free.image.pageCount),
      ("free", Lean.toJson s.free.image.header.freelistCount),
      ("mapped", Lean.toJson s.free.image.header.autoVacuum),
      ("overflow", Lean.toJson (s.claims.chains.flatMap (·.pages)).length),
      ("indexInterior", Lean.toJson (interiors.map (·.header.cellCount)).sum),
      ("indexRecords", Lean.toJson (indexes.map fun a => a.entries.length).sum)]
    match WholeImage.inspect schema s with
    | .error why => Lean.Json.mkObj (("logicalStop", Lean.toJson (reason why)) :: physical)
    | .ok c =>
      if (WholeImage.run schema file .full (.limited 1)).toOption != some (Report.observe .full (.limited 1) c.trace)
      then Lean.Json.mkObj [("logicalStop", Lean.toJson "run disagrees with snapshot")]
      else Lean.Json.mkObj (physical ++ [
        ("quick_check", views c.trace .quick), ("integrity_check", views c.trace .full)])

public def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected a closed database fixture")
  let file : Bytes := ⟨← IO.FS.readBinFile path⟩
  match WholeImage.run schema file .full .unlimited {maxPages := 0} with
  | .error (.tree 1 (.limit .pageLimit)) => pure ()
  | _ => throw (IO.userError "expected a page limit stop")
  IO.println (checkSnapshot file).compress
