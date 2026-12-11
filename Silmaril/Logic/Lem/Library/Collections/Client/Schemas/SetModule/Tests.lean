module

import Silmaril.Logic.Lem.Library.Collections.Client.Schemas.SetModule.Thms
import all Silmaril.Logic.Lem.Shallow.Standard
import all Silmaril.Logic.Lem.Standard.Carriers

/-! # Module verification on the polymorphic inclusion law with reduced imports

Original declarations at rems-project/lem 3802cb04b53d5f1096a464e51ecbfb2a750a7ccd.
See NOTICES/Lem/LICENSE.
-/

namespace Silmaril.Logic.Lem.Library.Collections.Client.Schemas.SetModule
open scoped Shallow
set_option maxRecDepth 60000
noncomputable section

private def files := lem_files% [
  "basic_classes.lem" => "type ordering = LT | EQ | GT
class ( SetType 'a )
  val {ocaml;coq} setElemCompare : 'a -> 'a -> ordering
end",
  "set.lem" => "open import Basic_classes
val isSubsetOf : forall 'a. SetType 'a => set 'a -> set 'a -> bool
declare hol      target_rep function isSubsetOf = infix `SUBSET`
declare isabelle target_rep function isSubsetOf = infix `\\<subseteq>`
lemma isSubsetOf_refl: (forall s. isSubsetOf s s)"]

private def target (isa : Bool) : Surface.Target := if isa then .isabelle else .hol

private def plan (isa : Bool) := Shallow.success
  (Standard.prepare (target isa) files.val (profile := Standard.mathematical (target isa))) (by cases isa <;> lem_rfl)

private def client (isa : Bool) := files.start (plan isa).val (by cases isa <;> lem_rfl)

attribute [local irreducible] client plan

private def check {t ss} (d : Standard.Linked t ss) (path : Elaboration.Key) :=
  let read := read? d.development (.refl _) (standard d) (CrossTarget.Scheduled.SpecPolicy.standard _)
    (d.development.files.extension.types_eq.symm ▸ d.prepared.carriers) none
  verify d.development read path

private def result (isa : Bool) := check (client isa)

example (isa : Bool) : Verified (p := (client isa).prepared) (client isa).development ["Set"] :=
  ((result isa ["Set"]).toOption.get (by cases isa <;> lem_rfl)).down

example : (result true ["Set_extra"]).toOption.isNone := by lem_rfl

end
end Silmaril.Logic.Lem.Library.Collections.Client.Schemas.SetModule
