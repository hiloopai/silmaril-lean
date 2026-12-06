module

import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.GuardBinding.Semantics.Activity.Defs
import Silmaril.Compiler.Core.Verified.GlobalBranch.Initialized.Defs
import Silmaril.Cerberus.Codec.WellFormed.Defs
meta import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.GuardBinding.Semantics.Activity.Defs
meta import Silmaril.Compiler.Core.Verified.GlobalBranch.Initialized.Defs
meta import Silmaril.Cerberus.Codec.WellFormed.Defs

open Silmaril.Cerberus Bmc.GlobalScalarInit

public def main (args : List String) : IO Unit := do
  let typed :: skeleton :: provenance :: gz :: extras := args |
    throw (IO.userError "usage: CheckSkeletonCorrespondence TYPED SKELETON PROVENANCE RUNTIME_CORE_SEXP_GZ [GUARD]")
  unless extras.length ≤ 1 do throw (IO.userError "expected at most one guard capture")
  let some c := TypedBranch.decode (← IO.FS.readFile typed) | throw (IO.userError "typed selection")
  let u ← match Branch.SkeletonV1.decode (← IO.FS.readFile skeleton) with
    | .ok u => pure u
    | .error msg => throw (IO.userError msg)
  let some sites := TypedBranch.Skeleton.decode (← IO.FS.readFile provenance) |
    throw (IO.userError "generation provenance")
  let out ← IO.Process.output {cmd := "gzip", args := #["-dc", gz]}
  let .ok doc := Codec.WellFormed.parseDocument out.stdout | throw (IO.userError "runtime document")
  unless out.exitCode == 0 && doc.commit == TypedProfile.commit do throw (IO.userError "runtime pin")
  -- As in the operational replay, use checked local initialization to supply
  -- slot observations. This is not an identification with upstream addresses.
  let seed : Mem.Concrete.State := {nextId := 6, lastAddress := 109}
  let some p := TypedBranch.Initialized.prepare c doc.file seed ∅ 256 20 21 22 |
    throw (IO.userError "initialized branch preparation")
  let some k := TypedBranch.Skeleton.check c p.shape.global.observed 22 u sites |
    throw (IO.userError "skeleton does not correspond to selected typed source")
  IO.println s!"checked source ID bijection {TypedBranch.Skeleton.idMap k.bindings}; raw po/ctrl and projected po/asw/ctrl agree"
  if let [path] := extras then
    let some g := TypedBranch.GuardBinding.decode (← IO.FS.readFile path) |
      throw (IO.userError "guard binding capture syntax")
    let some q := TypedBranch.GuardBinding.link k g |
      throw (IO.userError "guard capture does not link to typed branch and read")
    unless decide (TypedBranch.GuardBinding.Semantics.Decision.Matches g k.shape.body.compare q.guardLoad) do
      throw (IO.userError "queued decision does not match the signed guard profile")
    unless decide (TypedBranch.GuardBinding.Semantics.Activity.Matches k g) do
      throw (IO.userError "row guard trees do not match the six-row activity profile")
    IO.println s!"checked guard at {g.branchPath}: BindLet slot {g.decision.slot}, guard load {q.guardLoadId}, {g.support.length} support clauses; all six raw guard trees matched"
