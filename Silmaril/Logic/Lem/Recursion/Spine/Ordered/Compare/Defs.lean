module

public import Silmaril.Logic.Lem.Shallow.Standard
import all Silmaril.Logic.Lem.Shallow.Standard

/-! # The original List.listEqualBy and Bool conjunction -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Spine.Ordered.Compare
open Core
open scoped Shallow
set_option maxRecDepth 40000

/-- Excerpts from bool.lem lines 35–39 and list.lem lines 87–95 at
3802cb04b53d5f1096a464e51ecbfb2a750a7ccd. See NOTICES/Lem/LICENSE. -/
def inputs := lem_files% [
  "bool.lem" => "val (&&) [`and`] : bool -> bool -> bool
let (&&) b1 b2 = match (b1, b2) with
  | (true, true) -> true
  | _ -> false
end",
  "list.lem" => "open import Bool
val listEqualBy : forall 'a. ('a -> 'a -> bool) -> list 'a -> list 'a -> bool

let rec listEqualBy eq l1 l2 = match (l1,l2) with
  | ([], []) -> true
  | ([], (_::_)) -> false
  | ((_::_), []) -> false
  | (x::xs, y :: ys) -> (eq x y && listEqualBy eq xs ys)
end
declare termination_argument listEqualBy = automatic"]

def sources : Elaboration.Sources := (fun {ss} (_ : Shallow.Parsed ss) => ss) inputs

def target (isa : Bool) : Surface.Target := if isa then .isabelle else .hol
def project (isa : Bool) := inputs.standard (target isa) (by cases isa <;> lem_rfl)
abbrev types (isa : Bool) := (project isa).prepared.types
abbrev finalWorld (isa : Bool) := (project isa).development.world
def runtime (isa : Bool) : @Model (types isa) (finalWorld isa).frag :=
  (finalWorld isa).runtimeAt (project isa).development.files.extension.types_eq

def elt : Ty 1 := .param 0
def ty := Ty.arr (.arr elt (.arr elt .bool)) (binary elt elt .bool)

def value (isa : Bool) := (Shallow.value? (project isa).development ["List", "listEqualBy"] ⟨1, ty⟩).get
  (by cases isa <;> lem_rfl)

def conjunction (isa : Bool) := (Shallow.value? (project isa).development ["Bool", "&&"]
  ⟨0, .arr .bool (.arr .bool .bool)⟩).get (by cases isa <;> lem_rfl)

def saved (isa : Bool) := ((finalWorld isa).bodyAt ["List", "listEqualBy"]).get (by cases isa <;> lem_rfl)
theorem saved_type (isa : Bool) : (saved isa).scheme = ⟨1, ty⟩ := by cases isa <;> lem_rfl
def body (isa : Bool) : Term (finalWorld isa).frag Fin.elim0 ty :=
  cast (congrArg (Elaboration.Body (finalWorld isa).frag) (saved_type isa)) (saved isa).term

end Silmaril.Logic.Lem.Recursion.Spine.Ordered.Compare
