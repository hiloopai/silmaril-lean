module

public import Silmaril.Logic.Lem.Recursion.Spine.Ordered.Qualified.Lists.Defs
import all Silmaril.Logic.Lem.Shallow.Standard

/-! # OCaml Light list difference with an inferred Eq dictionary -/

@[expose] public section
namespace Silmaril.Logic.Lem.Classes.Adapter.ListMinus
open Core
open Recursion.Spine.Ordered.Qualified.Lists (operations bare structural target supply)
open scoped Shallow
set_option maxRecDepth 60000

/-- Excerpts from List and Caml_typedef at reMs Lem
3802cb04b53d5f1096a464e51ecbfb2a750a7ccd. See NOTICES/Lem/LICENSE.
The client opens List directly. -/
def files := lem_files% [
  "list.lem" => "open import Bool Basic_classes
val (::) : forall 'a. 'a -> list 'a -> list 'a
val foldl : forall 'a 'b. ('a -> 'b -> 'a) -> 'a -> list 'b -> 'a
let rec foldl f b l = match l with
  | []      -> b
  | x :: xs -> foldl f (f b x) xs
end
val any : forall 'a. ('a -> bool) -> list 'a -> bool
let any P l = foldl (fun r e -> P e || r) false l
val elem : forall 'a. Eq 'a => 'a -> list 'a -> bool
val elemBy : forall 'a. ('a -> 'a -> bool) -> 'a -> list 'a -> bool
let elemBy eq e l = any (eq e) l
let elem = elemBy (=)",
  "caml_typedef.lem" => "open import List
let rec list_minus (l1:list 'a) (l2:list 'a) : list 'a=
  match l1 with
  | [] -> []
  | h::t -> if (List.elem h l2) then list_minus t l2 else h::(list_minus t l2)
  end"]

open Recursion.Spine.Ordered.Qualified in
def sources (inlineEq : Bool) : Elaboration.Sources :=
  Lists.files operations ++ (if inlineEq then Lists.files structural else Lists.files bare) ++ Lists.files files

def input : (inlineEq : Bool) → Shallow.Parsed (sources inlineEq)
  | false => (operations.append bare).append files
  | true => (operations.append structural).append files

def a : Ty 1 := .param 0
def need : Requirement 1 := ⟨Library.Lists.eqClass, 0⟩
def minusType : Qualified := ⟨⟨1, .arr (.list a) (.arr (.list a) (.list a))⟩, [need]⟩
def elemType : Qualified := ⟨⟨1, .arr a (.arr (.list a) .bool)⟩, [need]⟩

noncomputable section
variable (isa inlineEq : Bool)

def program := (input inlineEq).standardWith (target isa) (supply inlineEq)
  (by cases isa <;> cases inlineEq <;> lem_rfl)
def context :=
  let p := program isa inlineEq
  let notes := p.prepared.classes.readNotes (w := p.development.world) p.development.files.extension.rules_eq
  (inventory notes (Elaboration.publicNames p.development.exports)).context

def minus := (Shallow.value? (program isa inlineEq).development ["Caml_typedef", "list_minus"] minusType.lower).get
  (by cases isa <;> cases inlineEq <;> lem_rfl)
def elem := (Shallow.value? (program isa inlineEq).development ["List", "elem"] elemType.lower).get
  (by cases isa <;> cases inlineEq <;> lem_rfl)

end
end Silmaril.Logic.Lem.Classes.Adapter.ListMinus
