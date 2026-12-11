module

public import Silmaril.Logic.Lem.Library.Strings.Source.Display
public import Silmaril.Logic.Lem.Library.Structural.Maybe.Selector
public import Silmaril.Logic.Lem.Shallow.Batch
import all Silmaril.Logic.Lem.Library.Strings.Source.Defs
import all Silmaril.Logic.Lem.Library.Structural.Maybe.Defs
import all Silmaril.Logic.Lem.Classes.Adapter.Defs

/-! # The parsed Show instance for Maybe

Excerpts from Lem 3802cb0, library/show.lem. See NOTICES/Lem/LICENSE.
-/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Strings.MaybeDisplay
open Core Shallow Elaboration
open Scalar (string)
set_option maxRecDepth 40000
open Structural.Maybe.Source (rep nominal)
open Structural.Maybe.Source.Selector (witness)

def ending := lem_files% [
  "show.lem" => "open import String Maybe
class (Show 'a)
  val show: 'a -> string
end

val stringFromMaybe : forall 'a. ('a -> string) -> maybe 'a -> string
let stringFromMaybe showX x =
  match x with
    | Just x -> \"Just (\" ^ showX x ^ \")\"
    | Nothing -> \"Nothing\"
  end

instance forall 'a. Show 'a => (Show (maybe 'a))
  let show x_opt = stringFromMaybe show x_opt
end",
  "client.lem" => "open import Maybe Show
val render : forall 'a. Show 'a => maybe 'a -> string
let render x = show x"]

def files := (Source.files.append Structural.Maybe.Source.files).append ending

/-- The scalar-preserving Maybe model constructed for the original selector. -/
abbrev base := Structural.Maybe.Source.Selector.model
abbrev D := Scalar.types base

variable (t : Surface.Target) (on : t = .hol ∨ t = .isabelle)

/-- Reuse the allocated Maybe constructors and the certified row tests. -/
def policyWith (M : TypeModel) (h : (Structural.Maybe.group Structural.Source.old).Realizes (Scalar.types M)) :=
  let a := ((Structural.Maybe.Source.check.plan h).withPatterns t).combine (Library.Adapter.adapter t M) rfl
  let b := (a.combine (Recursion.Source.adapter t _) rfl).combine (Directives.Linker.adapter t _) rfl
  b.combine (Classes.Adapter.adapter t _) rfl

def policy := policyWith t base witness

include on in
theorem checked : (linkFilesWith _ D (policy t).hooks files.val).toOption.isSome := by
  rcases on with rfl | rfl <;> lem_rfl

def linked := files.link _ D (policy t).hooks (checked t on)

theorem linked_ok : linkSourcesWith _ D (policy t).hooks _ = .ok (linked t on) :=
  files.link_ok (checked t on)

abbrev method := Ty.arr (.param (0 : Fin 1)) string
abbrev scheme : Scheme := ⟨1, .arr method (.arr (nominal 0) string)⟩

def display := (value? (linked t on).development ["Show", "stringFromMaybe"] scheme).get
  (by rcases on with rfl | rfl <;> lem_rfl)

abbrev clientScheme : Scheme := ⟨1, .arr (.prod method .bool) (.arr (nominal 0) string)⟩

def client := (value? (linked t on).development ["Client", "render"] clientScheme).get
  (by rcases on with rfl | rfl <;> lem_rfl)

attribute [local irreducible] linked display client Source.append
abbrev Bytes := List UInt8

def nothingText : Bytes := [78, 111, 116, 104, 105, 110, 103]
def justPrefix : Bytes := [74, 117, 115, 116, 32, 40]

def format {α : Type} (g : α → Bytes) (x : Option α) : Bytes :=
  x.elim nothingText (fun a => justPrefix ++ g a ++ [41])

abbrev pack (δ : TyEnv 1) := rep witness (k := 0) δ

def formatted (δ : TyEnv 1) : @Val 1 D δ clientScheme.body :=
  fun d x => format d.1 ((pack δ).symm x)

abbrev world := (linked t on).development.world

def model : Interpretation (world t on).frag :=
  ⟨D, (world t on).runtimeAt (linked t on).development.files.extension.types_eq⟩

def render : Term (world t on).frag Fin.elim0 clientScheme.body :=
  (Ref.mk clientScheme (client t on).symbol Ty.param).term clientScheme.body.subst_id

def observe (test : Term (world t on).frag Fin.elim0 (.arr clientScheme.body .bool)) :=
  (Term.app test (render t on)).close

end Silmaril.Logic.Lem.Library.Strings.MaybeDisplay
