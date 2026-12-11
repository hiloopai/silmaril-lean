module

import Silmaril.Logic.Lem.Standard.GenericCompare.Thms
import Silmaril.Logic.Lem.ToIsabelle.Basic.Standard
import all Silmaril.Logic.Lem.Shallow.Standard
import all Silmaril.Logic.Lem.Standard.Carriers

/-! # A continued import of Basic_classes.genericCompare

The ordering declaration and comparator come from rems-project/lem
3802cb04b53d5f1096a464e51ecbfb2a750a7ccd, library/basic_classes.lem.
See NOTICES/Lem/LICENSE.
-/

namespace Silmaril.Logic.Lem.Standard.GenericCompare.Tests
open scoped Shallow

private def basics := lem_files% [
  "basic_classes.lem" => "class (Eq 'a)
  val (=) [`isEqual`] : 'a -> 'a -> bool
end
val unsafe_structural_equality : forall 'a. 'a -> 'a -> bool
default_instance forall 'a. (Eq 'a)
  let (=) = unsafe_structural_equality
end
let inline {hol;isabelle} (=) = unsafe_structural_equality
type ordering = LT | EQ | GT
let genericCompare (less: 'a -> 'a -> bool) (equal: 'a -> 'a -> bool) (x : 'a) (y : 'a) =
  if less x y then
    LT
  else if equal x y then
    EQ
  else
    GT"]

private def client := lem_files% [
  "client.lem" => "include import Basic_classes
let other (l : 'a -> 'a -> bool) (e : 'a -> 'a -> bool) (x : 'a) (y : 'a) =
  if l x y then LT else if e x y then EQ else GT
let cmp (l : bool) (e : bool) = genericCompare (fun x y -> l) (fun x y -> e) true false
assert first : cmp true true = LT"]

noncomputable section
variable (t : Surface.Target) (on : t = .hol ∨ t = .isabelle)

private def initial := basics.standardWith t (some fullPredicates) (by rcases on with rfl | rfl <;> lem_rfl)

private def linked := client.resume (initial t on) (by rcases on with rfl | rfl <;> lem_rfl)

example : linkSources t _ (some fullPredicates) = .ok (initial t on) := basics.standardWith_ok _
example : linkAfter (initial t on) _ = .ok (linked t on) := client.resume_ok _ _

private def certified := (validate? (linked t on) ["Client", "genericCompare"]).get
  (by rcases on with rfl | rfl <;> lem_rfl)

private def answer (o : Ordering) :=
  returned (certified t on).ordering (linked t on).development.files.extension.types_eq o

example (f g : Nat → Bool) (x y : Bool) :
    (certified t on).value.apply (fun _ => ⟨Nat → Bool, fun _ => false⟩)
      (fun _ _ => x) (fun _ _ => y) f g = answer t on .gt ↔ x = false ∧ y = false := by
  refine ((certified t on).branch _ _ _ _ _ _).trans ?_
  cases x <;> cases y <;> decide

private def eqRef := (Shallow.value? (linked t on).development Library.Basic.Op.structural.key
  Library.Basic.Op.structural.scheme).get (by rcases on with rfl | rfl <;> lem_rfl)
private def first := Shallow.namedClaim (linked t on).development ["Client", "first"]
  (by rcases on with rfl | rfl <;> lem_rfl)
private abbrev ord := @Core.Ty.denote _ (linked t on).prepared.types Fin.elim0 VerifiedTargets.Emitted.Order.ord
private def actual := (certified t on).value.apply (fun _ => ⟨Bool, false⟩)
  (fun _ _ => true) (fun _ _ => true) true false

private theorem call : (first t on).claim.run =
    (eqRef t on).apply (fun _ => ord t on) (actual t on) (answer t on .lt) := by
  rcases on with rfl | rfl <;> lem_rfl

attribute [local irreducible] linked certified eqRef first

private theorem holds : (first t on).Holds := by
  have law := ((ToIsabelle.Basic.structural? (linked t on)).get (by rcases on with rfl | rfl <;> lem_rfl)).property.1
  have key : (eqRef t on).key = Library.Basic.Op.structural.key := by rcases on with rfl | rfl <;> lem_rfl
  exact (call t on).trans ((law.shallow (eqRef t on) key _ _ _).mpr (((certified t on).branch _ _ _ _ _ _).mpr rfl))

example (V : HOL4.FromLem.Family.Supply) :
    ((Development.hol4 V).I.obj (linked t on).signature).Entails ∅
      (HOL4.FromLem.Family.sentence V (Development.assertion (first t on).claim)) :=
  (Development.native_target_iff (first t on) ((Development.toHOL4 V).ρ.app _)
    (Development.hol4_expansive V _)).mp (holds t on)

example : (Development.isabelle.I.obj (linked t on).signature).Entails ∅
    (ToIsabelle.translate (Development.assertion (first t on).claim)) :=
  (Development.native_target_iff (first t on) (Development.toIsabelle.ρ.app _)
    (Development.isabelle_expansive _)).mp (holds t on)

-- The same body and scheme at a different key cannot stand in for the original export.
example : (Shallow.value? (linked t on).development ["Client", "other"] scheme).isSome = true ∧
    (validate? (linked t on) ["Client", "other"]).isSome = false := by
  rcases on with rfl | rfl <;> constructor <;> lem_rfl

end

private def swapped := lem_files% ["basic_classes.lem" => "type ordering = LT | EQ | GT
let genericCompare (l : 'a -> 'a -> bool) (e : 'a -> 'a -> bool) (x : 'a) (y : 'a) =
  if e x y then LT else if l x y then EQ else GT"]

private def reordered := lem_files% ["basic_classes.lem" => "type ordering = EQ | LT | GT
let genericCompare (l : 'a -> 'a -> bool) (e : 'a -> 'a -> bool) (x : 'a) (y : 'a) =
  if l x y then LT else if e x y then EQ else GT"]

private def wrongBody := lem_standard% swapped .hol
private def wrongLayout := lem_standard% reordered .isabelle

example : (validate? wrongBody).isSome = false := by lem_rfl
example : (validate? wrongLayout).isSome = false := by lem_rfl

end Silmaril.Logic.Lem.Standard.GenericCompare.Tests
