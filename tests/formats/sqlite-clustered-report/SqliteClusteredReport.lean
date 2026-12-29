module
import Batteries.Data.Except
import Lean.Data.Json
import Silmaril.Formats.Sqlite.Integrity.Clustered.Defs

open Lean (Json toJson)
open Silmaril.Formats Silmaril.Formats.Sqlite
open Integrity (Profile)
open Integrity.Clustered (Stop)
open Integrity.Report (Budget)

private def stopped (file : Bytes) (why : Stop) : IO Json := do
  for p in [Profile.quick, .full] do
    for cap in [Budget.limited Integrity.Report.defaultLimit, .limited 0, .limited 1, .limited 2, .unlimited] do
      unless Integrity.Clustered.run file p cap == .error why do
        throw (IO.userError "lost checker stop")
  return Json.mkObj [("stop", toJson (reprStr why))]

private def probe (file : Bytes) : IO Json := do
  let .error (.physical (.tree 1 (.limit _))) :=
      Integrity.Clustered.run file .quick .unlimited {maxPages := 0}
    | throw (IO.userError "expected reader exhaustion")
  match Integrity.WholeImage.read file with
  | .error e => stopped file (.physical e)
  | .ok s => match Schema.Clustered.bind s with
    | .error e => stopped file (.declaration e)
    | .ok b => match Integrity.Clustered.inspect b with
      | .error e => stopped file e
      | .ok xs =>
        let some rows := b.rows? | throw (IO.userError "lost projection")
        let ordinals ← xs.mapM fun
          | .primaryOrder table k =>
            if table == b.names.owner then pure k else throw (IO.userError "wrong owner")
          | _ => throw (IO.userError "unexpected issue")
        let tree := b.tree.assembly.tree
        let interiors := tree.pagesEvidence.filter (·.kind.isInterior)
        let declared := rows.map fun r =>
          [some r.a.toInt, r.v.map Int64.toInt, some r.b.toInt]
        let mut out := [("root", toJson b.tree.assembly.treeClaim.root),
          ("height", toJson (Integrity.WholeImage.height? Integrity.Tree.maxLevels tree)),
          ("interiors", toJson (interiors.map (·.header.cellCount)).sum),
          ("mapped", toJson s.free.image.header.autoVacuum), ("rows", toJson declared),
          ("ordinals", toJson ordinals)]
        for (name, p) in [("quick_check", Profile.quick), ("integrity_check", .full)] do
          let total := (Integrity.Report.project p xs).length
          let caps := [0, 1, 2, 3] ++ (if total > 100 then [99, 100, 101, total - 1, total, total + 1] else [])
          let budgets := [("default", Budget.limited Integrity.Report.defaultLimit), ("all", .unlimited)] ++
            caps.map fun n => (toString n, Budget.limited n)
          let mut views := []
          for (key, budget) in budgets do
            let .ok view := Integrity.Clustered.check b p budget
              | throw (IO.userError "lost bound report")
            unless view == Integrity.Report.observe p budget xs do
              throw (IO.userError "bound report disagrees with inspection")
            if key == "default" then
              unless Integrity.Clustered.run file p == .ok view do
                throw (IO.userError "default report disagrees with inspection")
            views := (key, Json.mkObj [("rows", toJson view.rows), ("total", toJson view.total),
              ("truncated", toJson view.truncated)]) :: views
          out := (name, Json.mkObj views) :: out
        return Json.mkObj out

public def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected a closed fixture")
  IO.println (← probe ⟨← IO.FS.readBinFile path⟩).compress
