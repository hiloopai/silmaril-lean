module

public import Silmaril.Logic.Lem.Library.Strings.ListDisplay.Thms
public import Silmaril.Logic.Lem.Library.Collections.Catalog.Thms
public import Silmaril.Logic.Lem.Library.Collections.Adapter.Thms
public import Silmaril.Logic.Lem.Shallow.Batch
import all Silmaril.Logic.Lem.Library.Strings.ListDisplay.Defs
import all Silmaril.Logic.Lem.Library.Collections.Adapter.Defs
import all Silmaril.Logic.Lem.Shallow.Standard

/-! # Lem's unannotated set formatter and its Show instance

The batch reuses the String and Show slices. The only collection
operation it imports is Set_extra.toList. Its value is supplied by the
mathematical collection model. Source excerpts from Lem 3802cb0,
library/{basic_classes,set_extra,show_extra}.lem. See NOTICES/Lem/LICENSE.
-/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Strings.SetDisplay
open Core Shallow Collections Elaboration
open Scalar (string)
set_option maxRecDepth 60000

def imports := lem_files% [
  "basic_classes.lem" => "type ordering = LT | EQ | GT
class ( SetType 'a )\x20
  val {ocaml;coq} setElemCompare : 'a -> 'a -> ordering
end"]

def ending := lem_files% [
  "set_extra.lem" => "open import Basic_classes
val toList        : forall 'a. SetType 'a => set 'a -> list 'a",
  "show_extra.lem" => "open import String Basic_classes Show
import Set_extra
let stringFromSet showX xs =
  \"{\" ^ Show.stringFromListAux showX (Set_extra.toList xs) ^ \"}\"

instance forall 'a. Show 'a, SetType 'a => (Show (set 'a))
  let show xs = stringFromSet show xs
end",
  "client.lem" => "open import Basic_classes Show Show_extra
val render : forall 'a. Show 'a, SetType 'a => set 'a -> string
let render s = show s"]

def files := ((imports.append Source.files).append ListDisplay.files).append ending

/-- The only allocated datatype is ordering. Use this common table for both
selections, presenting the scalar carriers as in the String link. -/
def prep := (success (Standard.prepare .hol imports.val) (by lem_rfl)).val
abbrev base := prep.types
abbrev D := Scalar.types base

theorem carriers : Carriers D := by
  rw [D, base, prep.scalars.eq_types]
  exact ⟨prep.sets, prep.maps⟩

def plan : Datatype.Adapter.Prepared := { prep.groups with
  types := D
  realizes := by rw [D, base, prep.scalars.eq_types]; exact prep.groups.realizes
  realizesNested := by rw [D, base, prep.scalars.eq_types]; exact prep.groups.realizesNested
  realizesIndexed := by rw [D, base, prep.scalars.eq_types]; exact prep.groups.realizesIndexed }

noncomputable section
variable (t : Surface.Target) (on : t = .hol ∨ t = .isabelle)

def enum := carriers.toList ((Standard.collectionDefaults D .toList).get rfl)

/-- Use the String adapters, the allocated datatype and the existing collection catalogue. -/
def policy :=
  let lib := (Library.Adapter.adapter t base).combine (Recursion.Source.adapter t D) rfl
  let a := ((lib.combine (plan.withPatterns t) rfl).combine (Directives.Linker.adapter t D) rfl)
  let r := (fun {r : Rules} (_ : Elaboration.Adapter r D) => r) a
  let cls := a.combine (Classes.Adapter.adapter t D) rfl
  let data := carriers.mathematical t none (Standard.partialChoices t (Standard.collectionDefaults D))
  Collections.over (t := t) data cls (Component.right (a := r) (b := Classes.Adapter.rules t) rfl)

include on in
theorem checked : (linkFilesWith _ D (policy t).hooks files.val).toOption.isSome := by
  rcases on with rfl | rfl <;> lem_rfl

def linked := files.link _ D (policy t).hooks (checked t on)

theorem linked_ok : linkSourcesWith _ D (policy t).hooks _ = .ok (linked t on) :=
  files.link_ok (checked t on)

abbrev scheme : Scheme := ⟨1, .arr .bool (.arr (.arr (.param 0) string) (.arr (set (.param 0)) string))⟩

def display := (value? (linked t on).development ["Show_extra", "stringFromSet"] scheme).get
  (by rcases on with rfl | rfl <;> lem_rfl)

abbrev clientScheme : Scheme :=
  ⟨1, .arr (.prod (.arr (.param 0) string) .bool) (.arr .bool (.arr (set (.param 0)) string))⟩

def client := (value? (linked t on).development ["Client", "render"] clientScheme).get
  (by rcases on with rfl | rfl <;> lem_rfl)

attribute [local irreducible] prep linked display client Source.quote
abbrev Bytes := List UInt8
abbrev Input (δ : TyEnv 1) := @Val 1 D δ (set (.param 0))

def format {α : Type} (g : α → Bytes) (xs : List α) : Bytes :=
  [123] ++ [59, 32].intercalate (xs.map g) ++ [125]

def formatted (δ : TyEnv 1) : @Val 1 D δ clientScheme.body :=
  fun showDict _ s => format showDict.1 (enum δ s)

abbrev world := (linked t on).development.world

def model : Interpretation (world t on).frag :=
  ⟨D, (world t on).runtimeAt (linked t on).development.files.extension.types_eq⟩

def render : Term (world t on).frag Fin.elim0 clientScheme.body :=
  (Ref.mk clientScheme (client t on).symbol Ty.param).term clientScheme.body.subst_id

def observe (test : Term (world t on).frag Fin.elim0 (.arr clientScheme.body .bool)) :=
  (Term.app test (render t on)).close

/-- Instantiate the set dictionary at byte strings, with the original string
method and the ordinary interpretation of a set of strings. -/
def strings : TyEnv 1 := fun _ => ⟨Bytes, []⟩

def items (s : Set Bytes) : List Bytes := enum strings (carriers.encode strings (.param 0) s)

def printSet (s : Set Bytes) : Bytes :=
  (client t on).apply strings ((Source.quote t on).apply Fin.elim0, true) true
    (carriers.encode strings (.param 0) s)

end
end Silmaril.Logic.Lem.Library.Strings.SetDisplay
