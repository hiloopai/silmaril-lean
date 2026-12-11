module

public import Silmaril.Logic.Lem.Recursion.Spine.Mutual.Adapter
public import Silmaril.Logic.Lem.Shallow.Standard
import all Silmaril.Logic.Lem.Shallow.Standard

/-! # Original curried equations through the standard file linker -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Spine.Mutual.Examples
open Elaboration
open scoped Shallow
set_option maxRecDepth 60000

def peers := lem_files% [
  "flags.lem" => "let turn b = if b then false else true",
  "flip.lem" => "import Flags
val left : forall 'a. bool -> list 'a -> bool
val right : forall 'a. list 'a -> bool -> bool
let rec left r (x :: xs) = right xs (Flags.turn r)
and right [] flag = flag
and left b [] = b
and right (x :: tl) k = left k tl",
  "client.lem" => "import Flip
assert l : Flip.left false [true]
assert r : Flip.right [true; false] false
assert p : Flip.left true [[false]; [true]; []]"]

def fold := lem_files% ["reduce.lem" => "
val reduce : forall 'a 'b. ('a -> 'b -> 'a) -> list 'b -> 'a -> 'a
let rec reduce op [] init = init
and reduce f (elem :: tl) acc = reduce f tl (f acc elem)
let last b a = if b then a else true
assert forward : reduce last [true; false] false
assert reverse : reduce last [false; true] false"]

def plain := lem_files% ["plain.lem" => "
let rec toggle flag [] = flag
and toggle b (k :: ys) = toggle (if k then b else true) ys
assert value : toggle false [false]"]

def texts {ss : Sources} (_ : Shallow.Parsed ss) := ss

def target (isa : Bool) : Surface.Target := if isa then .isabelle else .hol
variable (isa : Bool)
def prepared := (Shallow.success (Standard.prepare (target isa) fold.val) (by cases isa <;> lem_rfl)).val
def linked := fold.link _ (prepared isa).types (adapter (prepared isa)).hooks (by cases isa <;> lem_rfl)
def reduceType : Core.Ty 2 :=
  let a := Core.Ty.param 0
  let b := Core.Ty.param 1
  .arr (.arr a (.arr b a)) (.arr (.list b) (.arr a a))

def reduceName := (Shallow.value? (linked isa).development ["Reduce", "reduce"] ⟨2, reduceType⟩).get
  (by cases isa <;> lem_rfl)

variable {A B : Type} (a : A) (b : B)
def reduce : (A → B → A) → List B → A → A :=
  lem_at% (reduceName isa) [⟨A, a⟩, ⟨B, b⟩]
variable (f : A → B → A) (r : A)
theorem nil : reduce isa a b f [] r = r := by cases isa <;> lem_rfl
theorem cons (x : B) (xs : List B) :
    reduce isa a b f (x :: xs) r = reduce isa a b f xs (f r x) := by cases isa <;> lem_rfl

/-- The two projections of the checked declaration determine the answer
for any step, including noncommutative ones. -/
theorem foldl (xs : List B) : reduce isa a b f xs r = xs.foldl f r := by
  induction xs generalizing r with
  | nil => exact nil isa a b f r
  | cons x xs ih => exact (cons isa a b f r x xs).trans (ih _)

end Silmaril.Logic.Lem.Recursion.Spine.Mutual.Examples
