module

public import Silmaril.Logic.Lem.Shallow.Manual.OpaqueMap.Defs
public import Silmaril.Logic.Lem.Elaboration.Opaque.Thms
public import Silmaril.Logic.Lem.Shallow.Batch
import all Silmaril.Logic.Lem.Shallow.Standard
import all Silmaril.Logic.Lem.Shallow.Replay

/-! # Checked declaration and printer from the unchanged manual

Source from rems-project/lem at 3802cb04b53d5f1096a464e51ecbfb2a750a7ccd.
See NOTICES/Lem/LICENSE.
-/

@[expose] public section
namespace Silmaril.Logic.Lem.Shallow.Manual.OpaqueMap
open Core Elaboration
open scoped Shallow
set_option maxRecDepth 30000

lem_file display "manual/display43.lem" => "type map 'k 'v
declare ocaml    target_rep type map = `Pmap.map`\x20
declare isabelle target_rep type map = `Map.map`\x20
declare hol      target_rep type map = `fmap`
declare coq      target_rep type map = `fmap`"

def target (isa : Bool) : Surface.Target := if isa then .isabelle else .hol

def checked (isa : Bool) :=
  success (Opaque.linkParsed client (target isa) initial Standard.fixed display.val display.property)
    (by cases isa <;> lem_rfl)

theorem linked (isa : Bool) : link (target isa) _ = .ok (checked isa).val :=
  (Opaque.link_eq _ _ _ _ display.property).trans (checked isa).property

theorem declared (isa : Bool) :
    (publicNames (checked isa).val.source.development.exports).typeAt ["Display43", "map"] = some head :=
  (checked isa).val.published

section
attribute [local irreducible] checked

theorem carrier (isa : Bool) (args : Fin 2 → HOL.Pointed) :
    ((checked isa).val.source.development.world.types.interpret head Fin.elim0 args).carrier =
      ((args 0).carrier → Option (args 1).carrier) :=
  congrArg (fun f : head.Meaning => (f Fin.elim0 args).carrier) (checked isa).val.meaning

end

def record : Job → Option (Nat × Bool × Option String)
  | .install s d p =>
    let token := match d.val with
      | .directive (.typeRep _ _ [] ⟨_, .backend name []⟩) => some name
      | _ => none
    some (d.span.start.line, Standard.foreignSite (.install s d p), token)
  | _ => none

theorem sites (isa : Bool) :
    (checked isa).val.source.development.files.jobs.map record =
      [some (1, false, none), some (if isa then 3 else 4, true, Library.Collections.mapToken (target isa))] := by
  cases isa <;> lem_rfl

end Silmaril.Logic.Lem.Shallow.Manual.OpaqueMap
