module

import Silmaril.Logic.Lem.Standard.TheSpec.Thms
import Silmaril.Logic.Lem.Shallow.Batch
import all Silmaril.Logic.Lem.Shallow.Standard
import all Silmaril.Logic.Lem.Standard.Carriers

/-! # Kernel replay of Function_extra.THE_spec

The claim and relevant definitions come from rems-project/lem at
3802cb04b53d5f1096a464e51ecbfb2a750a7ccd. See NOTICES/Lem/LICENSE.
The import list and supporting files are reduced for this replay.
-/

namespace Silmaril.Logic.Lem.Standard.TheSpec
open scoped Shallow

private def basics := lem_files% [
  "bool.lem" => "val not : bool -> bool
let not b = match b with | true -> false | false -> true end
val (&&) [`and`] : bool -> bool -> bool
let (&&) b1 b2 = match (b1,b2) with | (true,true) -> true | _ -> false end
val (-->) [`imp`] : bool -> bool -> bool
let (-->) b1 b2 = match (b1,b2) with | (true,false) -> false | _ -> true end
val (<->) [`equiv`] : bool -> bool -> bool
let (<->) b1 b2 = match (b1,b2) with | (true,true) -> true | (false,false) -> true | _ -> false end
declare hol      target_rep function not x = `~` x
declare isabelle target_rep function not x = `\\<not>` x
declare hol      target_rep function (&&) = infix right_assoc 0 `/\\`
declare isabelle target_rep function (&&) = infix `\\<and>`
declare hol      target_rep function (-->) = infix `==>`
declare isabelle target_rep function (-->) = infix `\\<longrightarrow>`
declare hol      target_rep function (<->) = infix `<=>`
declare isabelle target_rep function (<->) = infix `\\<longleftrightarrow>`",
  "basic_classes.lem" => "open import Bool
class (Eq 'a)
  val (=) [`isEqual`] : 'a -> 'a -> bool
  val (<>) [`isInequal`] : 'a -> 'a -> bool
end
val unsafe_structural_equality : forall 'a. 'a -> 'a -> bool
let inline {hol;isabelle} (=) = unsafe_structural_equality"]

private def maybe := lem_files% [
  "maybe.lem" => "open import Bool Basic_classes
type maybe 'a = Nothing | Just of 'a
val maybeEqual : forall 'a. Eq 'a => maybe 'a -> maybe 'a -> bool
let inline {hol;isabelle} maybeEqual = unsafe_structural_equality
instance forall 'a. Eq 'a => (Eq (maybe 'a))
  let (=) = maybeEqual
  let (<>) x y = not (maybeEqual x y)
end"]

private def unfaithful := lem_files% ["maybe.lem" => "open import Basic_classes
type maybe 'a = Nothing | Just of 'a
instance forall 'a. Eq 'a => (Eq (maybe 'a))
  let (=) x y = false
  let (<>) x y = true
end"]

private def client := lem_files% [
  "function_extra.lem" => "open import Maybe Bool Basic_classes
val THE : forall 'a. ('a -> bool) -> maybe 'a
declare hol      target_rep function THE = `$THE`
declare isabelle target_rep function THE = `The_opt`
lemma ~{coq} THE_spec : (forall p x. (THE p = Just x) <-> ((p x) && (forall y. p y --> (x = y))))"]

-- Swapping the second comparison for reflexivity destroys uniqueness.
private def weakened := lem_files% [
  "function_extra.lem" => "open import Maybe Bool Basic_classes
val THE : forall 'a. ('a -> bool) -> maybe 'a
lemma ~{coq} THE_spec : (forall p x. (THE p = Just x) <-> ((p x) && (forall y. p y --> (x = x))))"]

private def sources := (basics.append maybe).append client
private def bad := (basics.append unfaithful).append client
private def weaker := (basics.append maybe).append weakened

noncomputable section
variable (t : Surface.Target) (on : t = .hol ∨ t = .isabelle)

private def batch := Shallow.success (linkFiles t sources.val (profile := mathematical t))
  (by rcases on with rfl | rfl <;> lem_rfl)

private def linked := Linked.mk (batch t on).val.1 ⟨sources.val, sources.property, (batch t on).val.2⟩

example : linkSources t _ (profile := mathematical t) = .ok (linked t on) :=
  linkSources_of_files sources.property (batch t on).property

private def certified := (validate? (linked t on)).get (by rcases on with rfl | rfl <;> lem_rfl)

example : (Development.plain.room (linked t on).signature).Entails ∅ (certified t on).val.claim.sentence :=
  (Development.adapted_sentence _ _).mpr (certified t on).property

-- The same claim with a different instance links. Its name and the
-- equation for THE alone cannot make the validator accept it.
example : ((linkFiles .hol bad.val (profile := mathematical .hol)).toOption.map
    fun b => (validate? (Linked.mk b.1 ⟨bad.val, bad.property, b.2⟩)).isSome) = some false := by lem_rfl

example : ((linkFiles .isabelle weaker.val (profile := mathematical .isabelle)).toOption.map
    fun b => (validate? (Linked.mk b.1 ⟨weaker.val, weaker.property, b.2⟩)).isSome) = some false := by lem_rfl

end
end Silmaril.Logic.Lem.Standard.TheSpec
