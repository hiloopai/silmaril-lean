module
import Batteries.Data.Except
import Lean.Data.Json
import Silmaril.Formats.Sqlite.Integrity.Resolved.Unique.Paired.Defs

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

/-- Only the explicit metadata goes into the bridge. Compare the derived
automatic observation afterwards against SQLite's independent introspection. -/
private def uniqueBinding (file : Bytes) (obs : List Observation) : IO Json := do
  let .ok s := WholeImage.read file
    | return Json.mkObj [("stop", toJson "physical")]
  let supplied := obs.filter fun o => o.summary[3]? == some (.text "c")
  if supplied.length > 1 then throw (IO.userError "expected at most one explicit observation")
  match Resolved.Unique.bind s supplied.head? with
  | .error why => return Json.mkObj [("stop", toJson (reprStr why))]
  | .ok b =>
    let expected := obs.filter fun o => o.summary[3]? == some (.text "u")
    unless expected == [b.observation] do throw (IO.userError "derived automatic metadata mismatch")
    if (Resolved.bind s obs).toOption.isSome then throw (IO.userError "legacy binding accepted NULL SQL")
    let pair := fun (p : IndexDef × BTree.Wire.Tree.Assembly) =>
      Json.mkObj [("name", toJson p.1.name), ("owner", toJson p.1.table),
        ("positions", toJson p.1.columns), ("unique", toJson p.1.unique),
        ("root", toJson p.2.treeClaim.root)]
    return Json.mkObj [("automatic", pair b.automatic),
      ("explicit", (b.extra.explicit?.map pair).getD .null),
      ("ownerSQL", toJson b.decl.row.sql), ("ownerRoot", toJson b.slots.owner.2.assembly.treeClaim.root),
      ("records", toJson b.automatic.2.entries.length)]

open Resolved.Unique in
private def pairedReport (file : Bytes) (obs : List Observation) : IO Json := do
  let [o] := obs | throw (IO.userError "expected one explicit observation")
  let s ← IO.ofExcept ((WholeImage.read file).mapError reprStr)
  let b ← IO.ofExcept ((Resolved.Unique.bind s (some o)).mapError reprStr)
  match Paired.inspect b with
  | .error why =>
    for p in [Profile.quick, .full] do
      for cap in [Report.Budget.limited 1, .unlimited] do
        unless Paired.run b p cap == .error why do throw (IO.userError "lost checker stop")
    return Json.mkObj [("stop", toJson (reprStr why))]
  | .ok c =>
    let indexes := c.table.indexes.map fun i => (i.spec.name, i.claim.root)
    let mut out := [("indexes", toJson indexes), ("owner", toJson c.table.claim.root),
      ("claims", toJson (s.claims.trees.map (·.root)))]
    for (name, p) in [("quick_check", Profile.quick), ("integrity_check", .full)] do
      let total := (Report.project p c.trace).length
      let limits := List.range 8 ++ (if total < 8 then [] else [99, 100, 101, total - 1, total, total + 1])
      let budgets := [("default", Report.Budget.limited Report.defaultLimit), ("all", .unlimited)] ++
        limits.map fun n => (toString n, .limited n)
      let mut views := []
      for (key, budget) in budgets do
        let v := Report.observe p budget c.trace
        if key == "1" || key == "all" || key == "default" then
          let result := if key == "default" then Paired.run b p else Paired.run b p budget
          unless result == .ok v do throw (IO.userError "run and inspected observation differ")
        views := (key, Json.mkObj [("rows", toJson v.rows), ("total", toJson v.total),
          ("truncated", toJson v.truncated)]) :: views
      out := (name, Json.mkObj views) :: out
    return Json.mkObj out

public def main (args : List String) : IO Unit := do
  let (path, probe) ← match args with
    | [path] => pure (path, _root_.check)
    | ["--paired", path] => pure (path, pairedReport)
    | ["--unique", path] => pure (path, uniqueBinding)
    | _ => throw (IO.userError "expected fixture path and JSON observations on stdin")
  let obs ← IO.ofExcept ((Json.parse (← (← IO.getStdin).getLine)).bind observations)
  IO.println (← probe ⟨← IO.FS.readBinFile path⟩ obs).compress
