module

public import Silmaril.Logic.Lem.Shallow.Standard
public import Silmaril.Logic.Lem.Library.Structural.Source.Thms
import all Silmaril.Logic.Lem.Shallow.Standard

/-! # The inferred helper in the original List.dest_init -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Spine.DestInit
open Core
open scoped Shallow
set_option maxRecDepth 40000

/-- Original declarations from list.lem and maybe.lem at
3802cb04b53d5f1096a464e51ecbfb2a750a7ccd. See NOTICES/Lem/LICENSE. -/
def inputs := lem_files% [
  "maybe.lem" => "type maybe 'a =\x20
  | Nothing
  | Just of 'a",
  "list.lem" => "open import Maybe
val (::) : forall 'a. 'a -> list 'a -> list 'a
val reverseAppend : forall 'a. list 'a -> list 'a -> list 'a (* originally named rev_append *)
let rec reverseAppend l1 l2 = match l1 with\x20
                                | [] -> l2
                                | x :: xs -> reverseAppend xs (x :: l2)
                               end
declare termination_argument reverseAppend = automatic
val reverse : forall 'a. list 'a -> list 'a (* originally named rev *)
let reverse l = reverseAppend l []\x20
val dest_init : forall 'a. list 'a -> maybe (list 'a * 'a)\x20

let rec dest_init_aux rev_init last_elem_seen to_process =
  match to_process with
    | []    -> (reverse rev_init, last_elem_seen)
    | x::xs -> dest_init_aux (last_elem_seen::rev_init) x xs
  end
declare termination_argument dest_init_aux = automatic

let dest_init l = match l with
  | [] -> Nothing
  | x::xs -> Just (dest_init_aux [] x xs)
end"]

def sources : Elaboration.Sources := (fun {ss} (_ : Shallow.Parsed ss) => ss) inputs

def target (isa : Bool) : Surface.Target := if isa then .isabelle else .hol
def project (isa : Bool) := inputs.standard (target isa) (by cases isa <;> lem_rfl)
abbrev types (isa : Bool) := (project isa).prepared.types
abbrev world (isa : Bool) := (project isa).development.world
def runtime (isa : Bool) : @Model (types isa) (world isa).frag :=
  (world isa).runtimeAt (project isa).development.files.extension.types_eq

def elt : Ty 1 := .param 0
def pair : Ty 1 := .prod (.list elt) elt
def ty : Ty 1 := .arr (.list elt) (.arr elt (.arr (.list elt) pair))
def value (isa : Bool) := (Shallow.value? (project isa).development ["List", "dest_init_aux"] ⟨1, ty⟩).get
  (by cases isa <;> lem_rfl)

def saved (isa : Bool) := ((world isa).bodyAt ["List", "dest_init_aux"]).get (by cases isa <;> lem_rfl)
theorem saved_type (isa : Bool) : (saved isa).scheme = ⟨1, ty⟩ := by cases isa <;> lem_rfl
def body (isa : Bool) : Term (world isa).frag Fin.elim0 ty :=
  cast (congrArg (Elaboration.Body (world isa).frag) (saved_type isa)) (saved isa).term

def expected {α : Type} (acc : List α) (y : α) (xs : List α) : List α × α :=
  let ys := acc.reverse ++ y :: xs
  (ys.dropLast, ys.getLast?.getD y)

open Library.Structural
def args (i : Fin 1) : Ty 1 :=
  (Datatype.Template.arguments ([.prod (.list (.param 0)) (.param 0)] : List (Numeric.Ty 1 0)) i).erase Fin.elim0

def output : Ty 1 := .named Maybe.head Library.Structural.Source.sizes args
def publicTy : Ty 1 := .arr (.list elt) output
def dest (isa : Bool) := (Shallow.value? (project isa).development ["List", "dest_init"] ⟨1, publicTy⟩).get
  (by cases isa <;> lem_rfl)

def optionTy : Ty 1 := (Maybe.header []).self Datatype.Adapter.anchor 0
def nothing (isa : Bool) := (Shallow.value? (project isa).development ["Maybe", "Nothing"] ⟨1, optionTy⟩).get
  (by cases isa <;> lem_rfl)
def just (isa : Bool) := (Shallow.value? (project isa).development ["Maybe", "Just"] ⟨1, .arr elt optionTy⟩).get
  (by cases isa <;> lem_rfl)

def params (isa : Bool) (δ : TyEnv 1) : TyEnv 1 := fun i => @Ty.denote _ (types isa) δ (args i)

/-- Specification in terms of the constructors of the same allocated datatype. -/
def result (isa : Bool) (δ : TyEnv 1) : @Val _ (types isa) δ publicTy :=
  fun xs => match xs with
    | [] => (nothing isa).apply (params isa δ)
    | y :: ys => (just isa).apply (params isa δ) (expected [] y ys)

def wrapper (isa : Bool) := ((world isa).bodyAt ["List", "dest_init"]).get (by cases isa <;> lem_rfl)
theorem wrapper_type (isa : Bool) : (wrapper isa).scheme = ⟨1, publicTy⟩ := by cases isa <;> lem_rfl
def publicBody (isa : Bool) : Term (world isa).frag Fin.elim0 publicTy :=
  cast (congrArg (Elaboration.Body (world isa).frag) (wrapper_type isa)) (wrapper isa).term

end Silmaril.Logic.Lem.Recursion.Spine.DestInit
