module

import Lean.Data.Json
public import Silmaril.Logic.Lem.Recursion.Unfold.Written.Inputs.Read
meta import Silmaril.Logic.Lem.Recursion.Unfold.Written.Inputs.Read
import Silmaril.Logic.Lem.Reconstruction.Whole.Standard
meta import Silmaril.Logic.Lem.Reconstruction.Whole.Standard
public import tests.lem.standard.Supplements
meta import tests.lem.standard.Supplements

/-! # Read recursive installations in all reference-positive Lem libraries -/

open Silmaril.Logic.Lem Elaboration Tests.Supplements
open Recursion.Unfold.Written (Governed)

/-- All combinations of the original library supplements preserve
the inversion used by the recursive installation check. -/
public theorem Silmaril.Logic.Lem.Tests.Supplements.governed (add : List String)
    (u : Library.Lists.Unfoldr.Supply outside) (t : Surface.Target) (p : Standard.Prepared t) :
    Governed (setup add u t p).rules := by
  cases t <;> simp only [setup] <;> split
  all_goals first
    | exact (Governed.standard p).unfoldr
    | exact Governed.standard p
    | split <;> first
      | exact (Governed.ordered p arb).unfoldr
      | exact Governed.ordered p arb
      | exact (Governed.standard p).unfoldr
      | exact Governed.standard p

-- Use the common positional report with the actual component and
-- hooks. No interpreter-only supply or linked function is called.
private def inspect (add : List String) (t : Surface.Target) (p : Standard.Prepared t)
    (fs : List Surface.File) : IO (List (List Key)) := do
  let c := setup add guarded t p
  match linkFilesWith c.rules c.prepared.types c.hooks fs with
  | .error err => throw <| IO.userError (toString err)
  | .ok d =>
    let B := Recursion.Unfold.Written.Inputs.bundle c.rules c.prepared.types (governed add guarded t p)
    let R := B.readerWith c.prepared c.incl 256 c.hooks
    let mut groups := #[]
    for row in R.report d rfl rfl do
      if let .install s ⟨_, .value (.recursive ..)⟩ pub := row.job then
        let names := pub.values.map s.key
        unless row.accepted do throw <| IO.userError s!"{repr t} declined {repr names}"
        groups := groups.push names
    return groups.toList

public def main (args : List String) : IO Unit := do
  let root :: paths := args | throw <| IO.userError "expected Lem repository and library paths"
  let ss ← paths.mapM fun path => do
    return (path, ← IO.FS.readFile (System.FilePath.mk root / System.FilePath.mk path))
  let fs ← IO.ofExcept (parseSources ss)
  for t in [Surface.Target.hol, .isabelle] do
    match Standard.prepare t fs (profile := profile t paths) with
    | .error err => throw <| IO.userError (toString err)
    | .ok p =>
      IO.println (Lean.toJson (← inspect (extras t paths) t p fs)).compress
