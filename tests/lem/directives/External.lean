module

import Silmaril.Logic.Lem.Directives.Linker.External.Sites
meta import Silmaril.Logic.Lem.Directives.Linker.External.Sites
import Silmaril.Logic.Lem.Directives.Linker.Whole.Read
meta import Silmaril.Logic.Lem.Directives.Linker.Whole.Read
import Silmaril.Logic.Lem.Directives.Linker.Whole.LibrarySites.Read
meta import Silmaril.Logic.Lem.Directives.Linker.Whole.LibrarySites.Read
import Silmaril.Logic.Lem.Directives.Linker.Whole.Printers.Read
meta import Silmaril.Logic.Lem.Directives.Linker.Whole.Printers.Read
import tests.lem.standard.Supplements
meta import tests.lem.standard.Supplements

/-! Check the original formats and sorts with the shared library supplies. -/

open Silmaril.Logic.Lem Elaboration CrossTarget Directives.Linker.External

-- Compare against the parsed files, independently of the installation list.
-- The linker orders modules by imports. Preserve the order within each file.
private def category : Surface.DeclNode → Option String
  | .backendModules .. => some "imports"
  | .directive (.termRep _ .function _ _ (.replacement e)) =>
    some (if e.val matches .backend _ then "quotation" else "replacement")
  | .directive (.termRep _ .function _ _ (.operator ..)) => some "operator"
  | .directive (.termRep _ .function _ _ (.special ..)) => some "format"
  | .directive (.termRep _ .function _ _ .undefined) => some "unavailable"
  | .directive (.typeRep ..) => some "type"
  | .directive (.sorts ..) => some "sorts"
  | .directive (.asciiRep _ .field ..) | .directive (.rename _ .field ..)
  | .directive (.termRep _ .field ..) | .directive (.patternMatch ..) => none
  | .directive (.termRep ..) => some "other"
  | .directive _ => some "admin"
  | _ => none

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
  let carriers : Reconstruction.Whole.InstallReaderAt _ (some b.policy) b.types :=
    Directives.Linker.Whole.LibrarySites.reader _ t b.target_eq c.prepared.machine
  let printers : Reconstruction.Whole.InstallReaderAt _ (some b.policy) b.types :=
    Directives.Linker.Whole.Printers.reader c.prepared c.incl c.hooks
  let combined := (reader.union carriers).union printers
  let cuts := Scheduled.sites b.development.files
  let original := (declarations fs).filter fun x => active t x.2.val && (category x.2.val).isSome
  let issued := (cuts.filter fun a => (category a.decl.val).isSome).map fun a => (a.scope.path, a.decl)
  for path in paths do
    let here := fun x : Sites.Row => x.2.span.start.file == path
    unless decide (original.filter here = issued.filter here) do
      throw (IO.userError s!"different selected directive list in {path} for {targetName t}")
  for a in cuts do
    let identity : {w v : World} → Extension w v → Bool := fun f => match f with
      | .id _ => true
      | _ => false
    let deferred := (a.decl.val matches .value (.inline ..)) && identity a.install.extension
    if let some kind := if deferred then some "deferred" else category a.decl.val then
      let src := a.decl.span.start
      let word := kind == "type" && a.scope.path == ["Machine_word"]
      let covered := (combined.install a.rules a.types a.install).isSome
      if !covered then
        throw (IO.userError s!"missing {kind} header at {src.file}:{src.line} for {targetName t}")
      if word && !(carriers a.rules a.types a.install).isSome then
        throw (IO.userError s!"missing word interpretation at {src.file}:{src.line} for {targetName t}")
      IO.println s!"inventory\t{targetName t}\t{src.file}\t{src.line}\t{kind}\t{covered}"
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
