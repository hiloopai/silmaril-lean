module

import Lean.Data.Json
import Silmaril.Logic.Lem.Recursion.Unfold.Written.Read
meta import Silmaril.Logic.Lem.Recursion.Unfold.Written.Read
import Silmaril.Logic.Lem.Recursion.Source.Written.Curried.Jobs
meta import Silmaril.Logic.Lem.Recursion.Source.Written.Curried.Jobs
import tests.lem.standard.Supplements
meta import tests.lem.standard.Supplements

/-! # Read recursive installations in all reference-positive Lem libraries -/

open Silmaril.Logic.Lem Elaboration Recursion.Unfold.Written Tests.Supplements

-- Inspect the proof-carrying installation reader. No interpreter-only
-- mathematical supply or linked function is called.
private def inspect {t : Surface.Target} {r : Rules} {D : Core.TypeModel} (h : Hooks (some r) D)
    (R : Reconstruction.Whole.InstallReader (law t) (some r)) (fs : List Surface.File) :
    IO (List (List Key)) := do
  match linkFilesWith r D h fs with
  | .error err => throw <| IO.userError (toString err)
  | .ok d =>
    let rows := Recursion.Source.Written.Curried.observe (C := contract t) (K := law t) R d.files rfl
    for (names, ok) in rows do
      unless ok do throw <| IO.userError s!"{repr t} declined {repr names}"
    return rows.map Prod.fst

private def jobs : (t : Surface.Target) → Standard.Prepared t → List Surface.File → IO (List (List Key))
  | .hol, p, fs =>
    inspect (t := .hol) (setup ["orderedARB", "unfoldr"] guarded .hol p).hooks (orderedReader p arb) fs
  | .isabelle, p, fs =>
    inspect (t := .isabelle) (setup ["unfoldr"] guarded .isabelle p).hooks (standardReader p) fs
  | _, _, _ => throw <| IO.userError "expected HOL or Isabelle"

public def main (args : List String) : IO Unit := do
  let root :: paths := args | throw <| IO.userError "expected Lem repository and library paths"
  let ss ← paths.mapM fun path => do
    return (path, ← IO.FS.readFile (System.FilePath.mk root / System.FilePath.mk path))
  let fs ← IO.ofExcept (parseSources ss)
  for t in [Surface.Target.hol, .isabelle] do
    match Standard.prepare t fs (profile := profile t paths) with
    | .error err => throw <| IO.userError (toString err)
    | .ok p =>
      IO.println (Lean.toJson (← jobs t p fs)).compress
