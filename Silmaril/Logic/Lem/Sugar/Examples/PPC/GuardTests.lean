module

import Silmaril.Logic.Lem.Sugar.Examples.PPC.Thms
import all Silmaril.Logic.Lem.Shallow.Standard
import all Silmaril.Logic.Lem.Standard.Carriers

namespace Silmaril.Logic.Lem.Sugar.Examples.PPC.Tests
open Core Elaboration Pattern.Partial
open scoped Shallow
set_option maxRecDepth 60000
set_option Elab.async false

-- Rename the image locals and make Basic_classes reachable
-- through a qualified import. No default SetType instance is supplied.
private def source := lem_files% [
  "basic_classes.lem" => "type ordering = LT | EQ | GT
class ( SetType 'a )
  val {ocaml;coq} setElemCompare : 'a -> 'a -> ordering
end",
  "maybe.lem" => "type maybe 'a = Nothing | Just of 'a",
  "machineDefUtils.lem" => "open import Maybe
import Basic_classes
let set_option_map g ys =
  { match g a with Just b -> b end | forall (a IN ys) |
    match g a with Just _ -> true | Nothing -> false end }"]

variable (t : Surface.Target) (on : t = .hol ∨ t = .isabelle)

private noncomputable def p := (Shallow.success (Standard.prepare t source.val (some Standard.fullPredicates))
  (by rcases on with rfl | rfl <;> lem_rfl)).val

private noncomputable def original := source.link (p t on).pointRules (p t on).types
  (OptionMap.guide.orElse (p t on).pointHooks) (by rcases on with rfl | rfl <;> lem_rfl)

private abbrev part {a} (plan : Standard.Prepared a) : Component plan.rules plan.pointRules plan.types :=
  Pattern.Partial.component plan.patterns _ _

example : (Guarded.verify? (p t on) (part _) (original t on).development).isSome := by
  rcases on with rfl | rfl <;> lem_rfl

-- The plain, independently certified image lacks the required class note.
example : (Guarded.verify? (OptionMap.plan t on) (part _) (OptionMap.linked t on).development).isNone := by
  rcases on with rfl | rfl <;> lem_rfl

-- A Boolean result still requires an instance even though there
-- are no active fields to project on either prover selection.
private def use := lem_files% ["consumer.lem" => "open import MachineDefUtils Maybe
val image : (bool -> maybe bool) -> set bool -> set bool
let image f xs = set_option_map f xs"]

example : (linkAfter (p t on).pointHooks (original t on).development use.val).toOption.isNone := by
  rcases on with rfl | rfl <;> lem_rfl

private def provide := lem_files% ["support.lem" => "open import Basic_classes
instance (SetType bool) let setElemCompare x y = EQ end"]

example : (linkAfter (p t on).pointHooks (original t on).development
    (provide.append use).val).toOption.isSome := by
  rcases on with rfl | rfl <;> lem_rfl

-- The same image requires coverage under the strict policy.
example : (linkFilesWith (p t on).rules (p t on).types
    (OptionMap.guide.orElse (p t on).hooks) source.val).toOption.isNone := by
  rcases on with rfl | rfl <;> lem_rfl

end Silmaril.Logic.Lem.Sugar.Examples.PPC.Tests
