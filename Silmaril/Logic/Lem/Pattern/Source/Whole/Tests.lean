module

import Silmaril.Logic.Lem.Pattern.Source.Whole.Read
import Silmaril.Logic.Lem.Reconstruction.Whole.Datatypes
import Silmaril.Logic.Lem.Shallow.Targets
import all Silmaril.Logic.Lem.Shallow.Standard
meta import Lean.Util.CollectAxioms
meta import Silmaril.Logic.Lem.Pattern.Source.Whole.Read
meta import Silmaril.Logic.Lem.Reconstruction.Whole.Datatypes
meta import Silmaril.Logic.Lem.Shallow.Targets

/-! # Simultaneous bindings in a complete, imported source development -/

namespace Silmaril.Logic.Lem.Pattern.Source.Whole.Tests
open Core Elaboration Reconstruction Reconstruction.Whole
open scoped Shallow
set_option maxRecDepth 4096

private def files := lem_files% [
  "base.lem" => "type box = Wrap of bool * bool
    let ((left,right) as whole) : bool * bool = (true,false)",
  "use.lem" => "open import Base
    let Wrap first second = Wrap right left
    let _ = (first,second)
    let answer = second"]
private abbrev texts {ss} (_ : Shallow.Parsed ss) := ss
private def project (isa : Bool) : Standard.Linked (if isa then .isabelle else .hol) (texts files) :=
  match isa with
  | false => lem_standard% files .hol
  | true => lem_standard% files .isabelle

private def initial {t} (a : Standard.Prepared t) := (Datatypes.reader a).atTypes a.types
private def all {t} (a : Standard.Prepared t) := (initial a).union (standard a (initial a))

private def names : Job → Option (List String)
  | .install _ ⟨_,.value _⟩ p => some p.values
  | _ => none

example (isa : Bool) : (project isa).development.files.jobs.filterMap names =
    [["whole","right","left"],["second","first"],[]] := by cases isa <;> lem_rfl

example (isa : Bool) :
    let d := project isa
    ((initial d.prepared).files? d.development.files rfl rfl).isNone := by cases isa <;> decide +kernel

example (isa : Bool) :
    let d := project isa
    let A := Datatypes.alignment d.prepared.groups
    ∃ x : BatchTree _ d.prepared.rules.target d.source.inputs (eraseBuild d.development),
      x.Matches (A.union (law d.prepared.patterns A)) :=
  (all (project isa).prepared).covers _ rfl rfl (by cases isa <;> decide +kernel)

private def values? {t ss} (d : Standard.Linked t ss) : Option (Bool × Bool) := do
  let first ← Shallow.value? d.development ["Use","first"] ⟨0,.bool⟩
  let answer ← Shallow.value? d.development ["Use","answer"] ⟨0,.bool⟩
  return (first.apply Fin.elim0,answer.apply Fin.elim0)

#guard [false,true].all fun isa => values? (project isa) == some (false,true)

-- Both names have the same scheme. Only one has this projection.
private def compare? {t ss} (d : Standard.Linked t ss) : Option (Bool × Bool) := do
  let first ← Shallow.value? d.development ["Use","first"] ⟨0,.bool⟩
  let second ← Shallow.value? d.development ["Use","second"] ⟨0,.bool⟩
  if h : (d.development.world.bodyAt first.key).isSome then
    let saved := first.saved h
    return ((original? (.id _) first.key saved).isSome, (original? (.id _) second.key saved).isSome)
  else none

example : compare? (project false) = some (true,false) := by lem_rfl

-- A partial lhs, repeated binder or a name visible only after this
-- job cannot acquire a certificate via the installation component.
#guard [Surface.Target.hol,.isabelle].all fun t =>
  ["type two = Empty | Full of bool let (Full x) = Full true",
   "let (x,x) = (false,true)", "let (x,y) = (false,x)"].all fun e =>
    !(Standard.linkSources t [("sample.lem",e)]).isOk

-- The two exported schemes erase to the same Core type. The imported
-- signatures distinguish a triple from a pair ending in a pair.
private def groups (t : Surface.Target) (swap : Bool) : Check Bool :=
  let input := "let (flat,nest) = ((true,false,true),(false,(true,false)))"
  let client := "open import Source
    val a : bool * bool * bool
    val b : bool * (bool * bool)
    let (a,b) = " ++ (if swap then "(nest,flat)" else "(flat,nest)")
  (Standard.linkSources t [("source.lem",input),("client.lem",client)]).map fun d =>
    ((all d.prepared).files? d.development.files rfl rfl).isSome

#guard [Surface.Target.hol,.isabelle].all fun t =>
  (groups t false).toOption == some true && !(groups t true).isOk

run_elab do
  for name in [``Header.names, ``Header.Registered.after, ``Original.after, ``Original.exported, ``Header.Matches.binds,
      ``Header.Matches.allowed, ``Header.Matches.declaration, ``Header.Matches.simultaneous, ``standard] do
    for ax in ← Lean.collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} uses unexpected axiom {ax}"

end Silmaril.Logic.Lem.Pattern.Source.Whole.Tests
