module

import Lean.Data.Json
import Silmaril.Logic.Lem.Recursion.Nominal.Binary.Sum
meta import Silmaril.Logic.Lem.Recursion.Nominal.Binary.Sum
import Silmaril.Logic.Lem.Recursion.Nominal.Binary.Classes2.Input
meta import Silmaril.Logic.Lem.Recursion.Nominal.Binary.Classes2.Input
import tests.lem.standard.Supplements
meta import tests.lem.standard.Supplements

/-! # The untouched Classes2 closure, followed by a separate client -/

open Silmaril.Logic.Lem Elaboration Recursion.Nominal Tests.Supplements Library
open Binary.Classes2 (client observe)

private def verify {t r} (p : Standard.Prepared t) (std : Component p.rules r p.types)
    (base : Adapter r p.types) (fs : List Surface.File) : Check Lean.Json :=
  let hooks := (Binary.extend p std base).hooks
  (linkFilesWith _ _ hooks fs).bind fun b => do
    let inc := Component.left (a := Binary.rules p.groups t) (b := r) (D := p.types) std.rules.1
    let part := std.trans (Component.right (a := Binary.rules p.groups t) (b := r) std.rules.1)
    let some x := Binary.check? inc (p.classes.trans part) b ["Classes2", "to_num_bintree"]
      | reject default "missing recursive equation"
    let a := x.layout.tree
    let pc := x.ops.profile
    unless x.decl.span.start.line == 22 && x.decl.span.start.file == "tests/backends/classes2.lem" &&
        a.name == "bintree" && a.path == ["Classes2"] && a.leaf == "Leaf" && a.node == "Node" &&
        pc.cls.path == ["Classes2", "Count"] && pc.index.val == 0 && pc.result == .nat do
      reject default "wrong source signature"
    let some _ := x.sum? part | reject default "cannot certify the selected counting and addition methods"
    let more ← parseSources [("client.lem", client)]
    let values ← (linkAfter hooks b more).bind observe
    unless values == [2, 15, 2, 15, 10, 9] do reject default s!"unexpected client values {values}"
    return .mkObj [("files", Lean.toJson (b.order.map (·.filename))), ("jobs", Lean.toJson b.files.jobs.length),
      ("sumLine", Lean.toJson x.decl.span.start.line), ("client", Lean.toJson values)]

private def check (hol : Bool) (fs : List Surface.File) (paths : List String) : Check Lean.Json :=
  if hol then (Standard.prepare .hol fs (profile := profile .hol paths)).bind fun p =>
    let a := Lists.Unfoldr.adapterWith guarded .hol p.groups
    let s := Indreln.Source.Comparison.Setup.overOrdered p arb a rfl
    verify p s.incl (a.combine (Collections.Ordered.adapter p arb) rfl) fs
  else (Standard.prepare .isabelle fs (profile := profile .isabelle paths)).bind fun p =>
    let a := Lists.Unfoldr.adapterWith guarded .isabelle p.groups
    let s := Indreln.Source.Comparison.Setup.combined p a rfl
    verify p s.incl (a.combine p.adapter rfl) fs

public def main (args : List String) : IO Unit := do
  let dir :: paths := args | throw (IO.userError "expected Lem root and relative paths")
  unless paths.length == 29 do throw (IO.userError "expected 29 inputs")
  let ss ← paths.mapM fun (file : String) => do
    return (file, ← IO.FS.readFile (System.FilePath.mk dir / file))
  let fs ← IO.ofExcept (parseSources ss)
  let h := Task.spawn fun _ => check true fs paths
  let i := Task.spawn fun _ => check false fs paths
  let hol ← IO.ofExcept h.get
  let isa ← IO.ofExcept i.get
  let reduced := Binary.Classes2.inputs.val.map fun f => (f.filename, f.source)
  IO.println (Lean.Json.mkObj [("hol", hol), ("isabelle", isa),
    ("client", .str client), ("reduced", Lean.toJson reduced)]).compress
