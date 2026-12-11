module

import Silmaril.Logic.Lem.Directives.Linker.External.Sites
meta import Silmaril.Logic.Lem.Directives.Linker.External.Sites
import Silmaril.Logic.Lem.Directives.Linker.Whole.Read
meta import Silmaril.Logic.Lem.Directives.Linker.Whole.Read
import tests.lem.standard.Supplements
meta import tests.lem.standard.Supplements

/-! Check the original formats and sorts with the shared library supplies. -/

open Silmaril.Logic.Lem Elaboration CrossTarget Directives.Linker.External

private def inspect (ss : Sources) (fs : List Surface.File) (t : Surface.Target) : IO Unit := do
  let paths := ss.map Prod.fst
  let .ok p := Standard.prepare t fs (profile := Tests.Supplements.profile t paths)
    | throw (IO.userError "failed to prepare the library")
  let c := Tests.Supplements.setup (Tests.Supplements.extras t paths) Tests.Supplements.guarded t p
  let .ok linked := linkSourcesWith c.rules c.prepared.types c.hooks ss
    | throw (IO.userError "failed to link the library")
  let b := Spine.ofCombined c.prepared c.incl c.hooks linked
  let cfg : Directives.Linker.Whole.Config t b.policy b.types :=
    { selected := b.target_eq, classes := some b.classes, hooks := b.hooks }
  let reader := Directives.Linker.Whole.builtin cfg
  for a in Scheduled.sites b.development.files do
    let requested := (Sites.destination a.decl.val).isSome || a.scope.path == ["Function"] ||
      (a.scope.path == ["Bool"] && !(a.decl.val matches .value ..))
    if requested then
      let src := a.decl.span.start
      unless (reader.install a.rules a.types a.install).isSome do
        throw (IO.userError s!"missing Whole evidence at {src.file}:{src.line} for {targetName t}")
      IO.println s!"whole\t{targetName t}\t{src.file}\t{src.line}"
  match Sites.audit b with
  | .error e => throw (IO.userError (toString e))
  | .ok batch =>
    for r in batch.readings do
      let (k, text, slots) := match r.typed with
        | .inl a => (a.key, "sorts", a.entries.map (·.getD "_"))
        | .inr p => (p.source.key, p.source.format, p.inputs.holes.map fun h =>
            match h.term.erase with | .var i => toString i.val | _ => "expression")
      let atPos := r.row.2.span.start
      IO.println (String.intercalate "\t" [targetName t, targetName r.target, atPos.file,
        toString atPos.line, String.intercalate "." k, text, String.intercalate "," slots])

private def accepts (t : Surface.Target) (fs : List Surface.File) : Bool :=
  match Datatype.Adapter.prepare t .unit fs with
  | .error _ => false
  | .ok p =>
    let adapter := (Directives.Linker.External.adapter t p.types).combine
      ((Directives.Linker.adapter t p.types).combine (p.adapter t) rfl) rfl
    (linkFilesWith _ p.types adapter.hooks fs).isOk

public def main (args : List String) : IO Unit := do
  if let "--probe" :: paths := args then
    for path in paths do
      let .ok fs := parseSources [("probe.lem", ← IO.FS.readFile path)]
        | throw (IO.userError "failed to parse a probe")
      IO.println (accepts .hol fs && accepts .isabelle fs)
    return
  let root :: names := args | throw (IO.userError "expected a root and file names")
  let ss ← names.mapM fun name => do
    return (name, ← IO.FS.readFile (System.FilePath.mk root / System.FilePath.mk name))
  let .ok fs := parseSources ss | throw (IO.userError "failed to parse the library")
  for t in [Surface.Target.hol, .isabelle] do inspect ss fs t
