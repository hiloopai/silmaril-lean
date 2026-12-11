module

public import Silmaril.Logic.Lem.Directives.Linker.Output.Defs
public import Silmaril.Logic.Lem.Directives.Linker.Plan

/-! # Recovering presentation across files and typed continuations -/

@[expose] public section
namespace Silmaril.Logic.Lem.Directives.Linker.Output
open Elaboration

abbrev Rows (t : Surface.Target) (fs : List Surface.File) (js : List Job) := {h // Records t fs js h}

def add (t : Surface.Target) {fs : List Surface.File} {js : List Job} (old : Rows t fs js) :
    (j : Job) → Check (Rows t fs (j :: js))
  -- The ordinary admin proposal would publish a value alias. Field
  -- presentations use the separate field namespace at the installation.
  | .install s ⟨l, .directive (.asciiRep ts .field p name)⟩ pub =>
    if on : installs t (.asciiRep ts .field p name) ∧ simpleAscii name then
      match hk : s.visible.fieldAt (components p) with
      | some _ => .ok ⟨_, .directive (pub := pub) on.1 (.fieldAscii hk on.2) (fun no => nomatch no) old.property⟩
      | none => reject l "unknown field presentation subject"
    else reject l "invalid field presentation"
  | .install s ⟨l, .directive d⟩ pub => do
    if on : installs t d then
      let some plan := propose t s l (.directive d) | reject l "unsupported presentation component"
      match ← plan with
      | ⟨.admin sym op, h⟩ =>
        have setting : Metadata s d sym op := by cases h; assumption
        -- Independent clients can try to rename the same imported module
        -- without seeing each other's lexical annotations.
        if free : sym.kind == .mod → (read old.val sym).renamed = none then
          return ⟨_, .directive (pub := pub) on setting free old.property⟩
        else reject l "duplicate output module rename"
      | _ => reject l "expected a presentation directive"
    else reject l "inactive presentation setting"
  | _ => reject default "expected a presentation job"

def fromJobs (t : Surface.Target) (fs : List Surface.File) : (newest : List Job) → Check (Rows t fs newest)
  | [] =>
    if ok : (spellings fs).all (fun x => simpleAscii x.2) then .ok ⟨defaults fs, .base ok⟩
    else reject default "invalid ASCII spelling in a signature"
  | j :: js => do
    let old ← fromJobs t fs js
    if skip : relevant t j = false then return ⟨old.val, .skip skip old.property⟩
    else add t old j

/-- Read all installation jobs, even for imported modules. A continuation
includes the earlier files' jobs. -/
def ofBuild {t reg w fs} (b : Build t reg w fs) : Check (Rows t fs b.files.jobs.reverse) :=
  fromJobs t fs b.files.jobs.reverse

end Silmaril.Logic.Lem.Directives.Linker.Output
