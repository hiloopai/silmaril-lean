module

import Silmaril.Logic.Lem.Directives.Cmm.Whole.Read
meta import Silmaril.Logic.Lem.Directives.Cmm.Whole.Read
import Silmaril.Logic.Lem.Directives.Linker.Whole.Printers.Read
meta import Silmaril.Logic.Lem.Directives.Linker.Whole.Printers.Read
import Silmaril.Logic.Lem.Reconstruction.Whole.Standard
meta import Silmaril.Logic.Lem.Reconstruction.Whole.Standard
import Silmaril.Logic.Lem.Standard.Cmm.Parameters.Thms
meta import Silmaril.Logic.Lem.Standard.Cmm.Parameters.Thms
import tests.lem.standard.Supplements
meta import tests.lem.standard.Supplements

/-! Compare selected directives from all example files with the actual issuing jobs. -/

open Silmaril.Logic.Lem Elaboration CrossTarget
open Reconstruction.Whole (Bundle)

private def wanted (d : Surface.DeclNode) :=
  d matches .directive .. | .backendModules .. | .value (.inline ..)

private def position (t : Surface.Target) (d : Surface.Decl) : String :=
  s!"{targetName t}\t{d.span.start.file}\t{d.span.start.line}"

private def inspect {t ss} (root : String) (b : Spine t ss)
    (read : Scheduled.Site b.world → Option String) : IO Unit := do
  let src := (declarations b.source.inputs).filter fun (_, d) =>
    d.span.start.file == root && active t d.val && wanted d.val
  let cuts := (Scheduled.sites b.development.files).filter fun a =>
    a.decl.span.start.file == root && wanted a.decl.val
  unless decide (src = cuts.map fun a => (a.scope.path, a.decl)) do
    throw (IO.userError s!"changed located directive sequence in {root}")
  for a in cuts do
    let some kind := read a | throw (IO.userError s!"failed directive or mutation check at {position t a.decl}")
    IO.println s!"{position t a.decl}\t{kind}\ttrue"

open Directives.Cmm.Whole in
private def cmm {r} (p : Standard.Prepared .hol) (inc : Component p.rules r p.types)
    {w s d pub} (hr : w.rules = some r) (hd : w.types = p.types) (i : CheckedInstallation w s d pub) :
    Option String := do
  guard (reader p inc hr hd i).isSome
  let .directive (.termRep .hol .function id [] (.replacement ⟨pos, .backend text⟩)) := d.val | none
  let change := fun (scope : Scope) (rhs : String) =>
    (entry? p inc hr hd scope pub ⟨d.span, written id pos rhs⟩ i.extension).isNone
  guard (change s (text ++ "'") && change {s with path := ["Other"]} text)
  if let some o := Standard.Cmm.candidate s d.val then
    let q := qualified o
    let n := (p.classes.trans inc).note hr (.definition o.key {q with needs := q.needs.reverse})
    let bad := w.prepend n
    guard (entry? p inc (w := bad) hr hd s pub d (.id bad)).isNone
    return "qualified"
  guard (entry? p inc hr hd s pub d (.id w)).isNone
  return "defined"

private def hol (root : String) (p : Standard.Prepared .hol) (ss : Sources) : IO Unit := do
  let hooks := (Standard.Cmm.Parameters.hol p).hooks
  let inc := (Standard.Cmm.standardPart p).trans (Pattern.Partial.Parameter.component p.patterns _ p.types)
  let .ok link := linkSourcesWith _ _ hooks ss | throw (IO.userError "Cmm link failed")
  let b := Spine.ofCombined p inc hooks link
  let base := Bundle.component p inc 256 hooks
  let full := (Bundle.ofInstall (Directives.Cmm.Whole.reader p inc)).union base
  inspect root b fun a => do
    guard (full.install a.rules a.types a.install).isSome
    if a.decl.val matches .directive (.typeRep ..) then return "type"
    cmm p inc a.rules a.types a.install
  unless (Standard.Cmm.Parameters.verify? p link.development).isSome &&
      (Directives.Cmm.checkHOL? p inc link.development .countable).isSome &&
      (Directives.Cmm.checkHOL? p inc link.development .minimal).isSome do
    throw (IO.userError "Cmm final symbol or imported primitive equations failed")

open Directives.Linker.Whole.Printers in
private def isabelle (root : String) (p : Standard.Prepared .isabelle) (ss : Sources) : IO Unit := do
  let cfg := Tests.Supplements.setup (Tests.Supplements.extras .isabelle (ss.map Prod.fst))
    Tests.Supplements.guarded .isabelle p
  let .ok link := linkSourcesWith _ _ cfg.hooks ss | throw (IO.userError "bitwise link failed")
  let b := Spine.ofCombined cfg.prepared cfg.incl cfg.hooks link
  let full := Bundle.component cfg.prepared cfg.incl 256 cfg.hooks
  inspect root b fun a => do
    guard (full.install a.rules a.types a.install).isSome
    guard (reader cfg.prepared cfg.incl cfg.hooks 256 a.rules a.types a.install).isSome
    let .directive (.termRep .isabelle .function id xs (.replacement e)) := a.decl.val | none
    if xs.isEmpty then return "quotation"
    let ⟨u, _⟩ ← Unsigned.read e.val
    let refuses := fun (v : Unsigned) =>
      let node := Surface.DeclNode.directive (.termRep .isabelle .function id xs (.replacement {e with val := v.rhs}))
      (candidate cfg.prepared a.scope a.pub a.rules cfg.incl cfg.hooks 256 a.types
        {a.decl with val := node} a.install.extension).isNone
    guard (refuses {u with x := u.y, y := u.x} && refuses {u with text := if u.text == "<<" then ">>" else "<<"})
    return "shift"

public def main (args : List String) : IO Unit := do
  let mode :: dir :: paths@(root :: _) := args | throw (IO.userError "expected mode, directory and input files")
  let ss ← paths.mapM fun (f : String) => do
    return (f, ← IO.FS.readFile (System.FilePath.mk dir / f))
  let .ok fs := parseSources ss | throw (IO.userError "cannot parse original files")
  if mode == "demand" then
    for t in [Surface.Target.hol, .isabelle] do
      for (_, d) in declarations fs do
        if wanted d.val && active t d.val then IO.println (position t d)
  else if mode == "hol" then
    let .ok p := Standard.prepare .hol fs (profile := Tests.Supplements.profile .hol paths)
      | throw (IO.userError "cannot prepare Cmm")
    hol root p ss
  else if mode == "isabelle" then
    let .ok p := Standard.prepare .isabelle fs (profile := Tests.Supplements.profile .isabelle paths)
      | throw (IO.userError "cannot prepare bitwise compatibility")
    isabelle root p ss
  else throw (IO.userError "unknown mode")
