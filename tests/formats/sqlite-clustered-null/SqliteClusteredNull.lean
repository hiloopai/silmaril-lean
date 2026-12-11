module
import Batteries.Data.Except
import Lean.Data.Json
import Silmaril.Formats.Sqlite.Integrity.Clustered.Diagnostic.Defs

open Lean (Json toJson)
open Silmaril.Formats Silmaril.Formats.Sqlite
open Integrity (Profile)
open Integrity.Report (Budget)
open Integrity.Clustered

private def probe (file : Bytes) : IO Json := do
  match Integrity.WholeImage.read file with
  | .error e => return Json.mkObj [("physical", toJson (reprStr e))]
  | .ok s => match Schema.Clustered.bind s with
    | .error e => return Json.mkObj [("declaration", toJson (reprStr e))]
    | .ok b =>
      let modes := [("quick_check", Profile.quick), ("integrity_check", .full)]
      let some ts := Diagnostic.terms? b | do
        for (_, p) in modes do
          for m in [Budget.limited 1, .limited 0, .unlimited] do
            unless Diagnostic.check b p m == .error .projection do
              throw (IO.userError "lost projection stop")
        return Json.mkObj [("projection", toJson true)]
      let xs := Diagnostic.trace b.names ts
      let hasNull := ts.any fun t => t.a.isNone || t.b.isNone
      let schedule ← xs.mapM fun i => do
        let k ← match i with
          | .primaryOrder _ k | .notNull _ _ k => pure k
          | _ => throw (IO.userError "unexpected issue")
        pure (k, i.message)
      let tree := b.tree.assembly.tree
      let sites := tree.pagesEvidence.flatMap fun page =>
        page.cells.map fun c => (page.number, c.span.start, page.kind.isInterior)
      let terms := ts.map fun t => [t.b.map Int64.toInt, t.a.map Int64.toInt, t.v.map Int64.toInt]
      let mut out := [("terms", toJson terms), ("schedule", toJson schedule),
        ("height", toJson (Integrity.WholeImage.height? Integrity.Tree.maxLevels tree)),
        ("sites", toJson sites), ("root", toJson b.tree.assembly.root)]
      for (name, p) in modes do
        let count := (Integrity.Report.project p xs).length
        let caps := [0, 1, 2, 3, 4, 5, 6, 7, 8] ++
          (if count > 100 then [99, 100, 101, count - 1, count, count + 1] else [])
        let budgets := [("default", Budget.limited Integrity.Report.defaultLimit), ("all", .unlimited)] ++
          caps.map fun k => (toString k, Budget.limited k)
        let mut views := []
        for (key, budget) in budgets do
          let .ok view := Diagnostic.check b p budget | throw (IO.userError "lost raw projection")
          unless view == Integrity.Report.observe p budget xs do
            throw (IO.userError "changed diagnostic order or total")
          if hasNull then
            unless Integrity.Clustered.check b p budget == .error .projection && !view.issues.isEmpty do
              throw (IO.userError "NULL key passed or strict stop changed")
          else
            unless Integrity.Clustered.check b p budget == .ok view do
              throw (IO.userError "typed trace disagrees")
          views := (key, toJson (view.rows, view.total, view.truncated)) :: views
        out := (name, Json.mkObj views) :: out
      return Json.mkObj out

public def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected a closed fixture")
  IO.println (← probe ⟨← IO.FS.readBinFile path⟩).compress
