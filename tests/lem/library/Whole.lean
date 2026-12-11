module

import Silmaril.Logic.Lem.Library.Whole.Supplied
meta import Silmaril.Logic.Lem.Library.Whole.Supplied
import tests.lem.standard.Supplements
meta import tests.lem.standard.Supplements
import Lean.Data.Json

/-! # Whole readings for both selections of one original library batch -/

open Silmaril.Logic.Lem Elaboration Tests.Supplements
open Lean (Json toJson)

-- Follow the shared policy selection. No job is identified by name.
private def policy (add : List String) (t : Surface.Target) (p : Standard.Prepared t) :
    Library.Whole.Supplied (setup add guarded t p).prepared (setup add guarded t p).rules := by
  unfold setup
  split
  · split <;> split
    · exact .overOrdered _ arb
    · exact .ordered _ arb
    · exact .unfoldr _
    · exact .standard _
  · split
    · exact .unfoldr _
    · exact .standard _

private def row (j : Reconstruction.Whole.JobResult) : Json :=
  let (kind, key, names, metadata) := match j.job with
    | .definition k .. => ("definition", k, [], [])
    | .claim k .. => ("claim", k, [], [])
    | .install s _ p => ("install", s.path, p.values, p.metadata)
  .mkObj [("fileIndex", toJson j.fileIndex), ("file", toJson j.filename), ("jobIndex", toJson j.jobIndex),
    ("offset", toJson j.span.start.offset), ("stop", toJson j.span.stop.offset),
    ("line", toJson j.span.start.line), ("column", toJson j.span.start.column),
    ("job", toJson kind), ("key", toJson key), ("public", toJson names), ("metadata", toJson metadata),
    ("ok", toJson j.accepted)]

private def emit (data : Json) : IO Unit := do
  IO.println data.compress
  (← IO.getStdout).flush

private def inspect (t : Surface.Target) (ss : Sources) (fs : List Surface.File) : IO Unit := do
  let paths := ss.map Prod.fst
  let add := extras t paths
  match Standard.prepare t fs (profile := profile t paths) with
  | .error e => throw (IO.userError (toString e))
  | .ok p =>
    let c := setup add guarded t p
    match linkSourcesWith c.rules c.prepared.types c.hooks ss with
    | .error e => throw (IO.userError (toString e))
    | .ok src =>
      let b := src.development
      let R := Library.Whole.Supplied.reader c (policy add t p)
      let rows := R.report b rfl rfl
      let target := toJson (CrossTarget.targetName t)
      emit (.mkObj [("target", target), ("order", toJson (b.order.map (·.filename))),
        ("jobs", toJson b.files.jobs.length), ("supplies", toJson add), ("report", toJson (rows.map row))])
      -- Request the data-retaining traversal on the very same build. Do not
      -- evaluate any claim or try to reduce the certificate's tree in the kernel.
      emit (.mkObj [("target", target), ("certificate", toJson (R.readBuild? b rfl rfl).isSome)])

public def main (args : List String) : IO Unit := do
  let dir :: paths := args | throw (IO.userError "expected a Lem checkout and its library paths")
  let ss ← paths.mapM fun (path : String) => do return (path, ← IO.FS.readFile (System.FilePath.mk dir / path))
  let fs ← IO.ofExcept (parseSources ss)
  inspect .hol ss fs
  inspect .isabelle ss fs
