module

meta import Silmaril.Compiler.Core.Verified.GlobalBranch.Comparison.Thms
meta import Silmaril.Cerberus.Codec.WellFormed.Defs

open Silmaril.Cerberus Bmc.GlobalScalarInit
open TypedBranch.Skeleton
open TypedBranch.GuardBinding.Semantics.Decision (wireName)

private meta def fixture (suffix : String) := IO.FS.readFile
  s!"tests/cerberus/fixtures/global-reader-branch-{suffix}-v1.sexp"

#eval show IO Unit from do
  let some c := TypedBranch.decode (← fixture "typed") | throw (IO.userError "typed capture")
  let .ok u := Branch.SkeletonV1.decode (← fixture "skeleton") | throw (IO.userError "skeleton")
  let some sites := decode (← fixture "provenance") | throw (IO.userError "source occurrences")
  let runtime ← IO.Process.output {cmd := "gzip", args := #["-dc",
    "benchmarks/cerberus-elaboration/oracle/cast-narrow/core.sexp.gz"]}
  let .ok doc := Codec.WellFormed.parseDocument runtime.stdout | throw (IO.userError "runtime")
  unless runtime.exitCode == 0 && doc.commit == TypedProfile.commit do throw (IO.userError "runtime pin")
  let seed : Mem.Concrete.State := {nextId := 6, lastAddress := 109}
  let some p := TypedBranch.Initialized.prepare c doc.file seed ∅ 256 20 21 22 |
    throw (IO.userError "certified initialization")
  let some k := check c (TypedBranch.Initialized.SlotRun.observations p.slot p.createId p.storeId)
    p.first u sites | throw (IO.userError "source certificate")
  let some g := Projected.decode (← fixture "projected") >>= (·.executions.head?) |
    throw (IO.userError "projection")
  unless p.pin && p.roles k.bindings && p.edges k.bindings g do throw (IO.userError "selected roles or edges")
  let swapped := k.bindings.map fun (e,t) =>
    ({e with aid := if e.aid == 3 then 4 else if e.aid == 4 then 3 else e.aid},t)
  let stale := {g with relations := g.relations.map fun r =>
    if r.keys == ("core",wireName "rf") then {r with returned := some [(1,2),(5,3)]} else r}
  let noInitial := {g with active := g.projected}
  unless !p.roles swapped && !p.edges k.bindings stale && !p.edges k.bindings noInitial do
    throw (IO.userError "selected comparison accepted changed roles or graph")
