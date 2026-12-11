module

import Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Finite.Thms
import all Silmaril.Logic.Lem.Library.Collections.Client.Choice.Source
import all Silmaril.Logic.Lem.Shallow.Standard
import all Silmaril.Logic.Lem.Standard.Carriers

/-! # Kernel checks of choice, equality and strict inclusion -/

namespace Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Finite
open scoped Shallow
set_option maxRecDepth 60000
set_option Elab.async false
noncomputable section

private def choice (isa : Bool) :=
  let d := Client.Choice.linked isa
  Finite.Choice.prove? d.development (standard d) (.refl _)

example : (choice true .sing).isSome := by lem_rfl
example : (choice false .sing).isSome := by lem_rfl

-- The reduced imports omit the specialized Eq (set 'a) instance.
example : (choice true .member).isNone := by lem_rfl

private def files := lem_files% [
  "basic_classes.lem" => "type ordering = LT | EQ | GT
class ( SetType 'a )
  val {ocaml;coq} setElemCompare : 'a -> 'a -> ordering
end
val defaultCompare : forall 'a. 'a -> 'a -> ordering
declare hol target_rep function defaultCompare =
declare isabelle target_rep function defaultCompare =
default_instance forall 'a. (SetType 'a)
  let setElemCompare = defaultCompare
end",
  "set.lem" => "open import Basic_classes
val isProperSubsetOf : forall 'a. SetType 'a => set 'a -> set 'a -> bool
assert strict : isProperSubsetOf ({}:set nat) {}
assert unsupported : true"]

private def plan := Shallow.success
  (Standard.prepare .hol files.val (profile := Standard.mathematical .hol)) (by lem_rfl)
private def client := files.start plan.val (by lem_rfl)
private def read := decide? client.development (standard client) (.refl _)
  (client.development.files.extension.types_eq.symm ▸ client.prepared.carriers) []

private def refuted : Signed client.development ["Set","strict"] := (read ["Set","strict"]).get (by lem_rfl)

private theorem no : refuted.2.val = false := by lem_rfl

attribute [local irreducible] client refuted

open Development in
example (V : HOL4.FromLem.Family.Supply) :
    ¬ ((hol4 V).I.obj (adapted client.development)).Entails ∅
      (HOL4.FromLem.Family.sentence V refuted.1.claim.sentence) :=
  fun yes => Bool.false_ne_true (no.symm.trans ((Signed.hol4 refuted V).mp yes))

example : (read ["Set","unsupported"]).isNone := by lem_rfl

end
end Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Finite
