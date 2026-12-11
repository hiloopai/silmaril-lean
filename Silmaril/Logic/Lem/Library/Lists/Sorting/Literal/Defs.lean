module

public import Silmaril.Logic.Lem.Library.Lists.Extra.Literal.Defs
public import Silmaril.Logic.Lem.Shallow.Batch
import all Silmaril.Logic.Lem.Shallow.Replay
import all Silmaril.Logic.Lem.Shallow.Standard

/-! # The original Sorting insertion, adjacent predicate and two sorting functions

Selected declarations from rems-project/lem at
3802cb04b53d5f1096a464e51ecbfb2a750a7ccd. See NOTICES/Lem/LICENSE.
-/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Lists.Sorting.Literal
open Core Shallow
set_option maxRecDepth 60000
set_option Elab.async false

lem_file bools "bool.lem" => "val (&&) [`and`] : bool -> bool -> bool
let (&&) b1 b2 = match (b1, b2) with
  | (true, true) -> true
  | _ -> false
end
val (-->) [`imp`] : bool -> bool -> bool
let (-->) b1 b2 = match (b1, b2) with
  | (true, false) -> false
  | _ -> true
end"

lem_file lists "list.lem" => "val (::) : forall 'a. 'a -> list 'a -> list 'a
val foldl : forall 'a 'b. ('a -> 'b -> 'a) -> 'a -> list 'b -> 'a (* originally foldl *)
let rec foldl f b l = match l with
  | []      -> b
  | x :: xs -> foldl f (f b x) xs
end
declare termination_argument foldl = automatic
declare hol      target_rep function foldl = `FOLDL`
declare isabelle target_rep function foldl = `List.foldl`"

lem_file sorting "sorting.lem" => "open import Bool List
val isSortedBy : forall 'a. ('a -> 'a -> bool) -> list 'a -> bool
let rec isSortedBy cmp l = match l with
  | [] -> true
  | x1 :: xs ->
    match xs with
      | [] -> true
      | x2 :: _ -> (cmp x1 x2 && isSortedBy cmp xs)
    end
end
declare termination_argument isSortedBy = automatic
declare isabelle target_rep function isSortedBy = `sorted_wrt`
declare hol      target_rep function isSortedBy = `SORTED`
val insertBy : forall 'a. ('a -> 'a -> bool) -> 'a -> list 'a -> list 'a
val insertSortBy: forall 'a. ('a -> 'a -> bool) -> list 'a -> list 'a
let rec insertBy cmp e l = match l with
  | [] -> [e]
  | x :: xs -> if cmp x e then x :: (insertBy cmp e xs) else (e :: x :: xs)
end
declare termination_argument insertBy = automatic
let insertSortBy cmp l = List.foldl (fun l e -> insertBy cmp e l) [] l
declare isabelle target_rep function insertBy = `insert_sort_insert_by`
declare isabelle target_rep function insertSortBy = `insert_sort_by`
declare {hol} rename function insertBy = INSERT_SORT_INSERT
declare {hol} rename function insertSortBy = INSERT_SORT
lemma insertBy_1: (forall l e cmp. ((forall x y z. cmp x y && cmp y z --> cmp x z) && isSortedBy cmp l) --> isSortedBy cmp (insertBy cmp e l))
val sortBy: forall 'a. ('a -> 'a -> bool) -> list 'a -> list 'a
let inline sortBy = insertSortBy
declare isabelle target_rep function sortBy = `sort_by`
declare hol      target_rep function sortBy = `QSORT`"

def sources := (bools.append lists).append sorting

noncomputable section

variable (isa : Bool)

/-- Standard checks the original definitions and selected printers. The polymorphic
claim needs full predicate quantification. True selects Isabelle, false selects HOL4. -/
def linked := sources.standardWith (Extra.Literal.target isa) (some Standard.fullPredicates)
  (by cases isa <;> lem_rfl)

def obligation := namedObligation (linked isa).development ["Sorting", "insertBy_1"]
  (by cases isa <;> lem_rfl)

def sortedScheme : Scheme :=
  ⟨1, let a := Ty.param 0; (a.arr (a.arr .bool)).arr (a.list.arr .bool)⟩

def insertionScheme : Scheme :=
  ⟨1, let a := Ty.param 0; (a.arr (a.arr .bool)).arr (a.arr (a.list.arr a.list))⟩

def sortedRef := (value? (linked isa).development ["Sorting", "isSortedBy"] sortedScheme).get
  (by cases isa <;> lem_rfl)

def insertionRef := (value? (linked isa).development ["Sorting", "insertBy"] insertionScheme).get
  (by cases isa <;> lem_rfl)

def sorted (δ : TyEnv 1) : ((δ 0).carrier → (δ 0).carrier → Bool) → List (δ 0).carrier → Bool :=
  (sortedRef isa).apply δ

def insert (δ : TyEnv 1) :
    ((δ 0).carrier → (δ 0).carrier → Bool) → (δ 0).carrier → List (δ 0).carrier → List (δ 0).carrier :=
  (insertionRef isa).apply δ

def sortScheme : Scheme :=
  ⟨1, let a := Ty.param 0; (a.arr (a.arr .bool)).arr (a.list.arr a.list)⟩

def sortRef := (value? (linked isa).development ["Sorting", "sortBy"] sortScheme).get
  (by cases isa <;> lem_rfl)

def insertSortRef := (value? (linked isa).development ["Sorting", "insertSortBy"] sortScheme).get
  (by cases isa <;> lem_rfl)

def sort (δ : TyEnv 1) : ((δ 0).carrier → (δ 0).carrier → Bool) → List (δ 0).carrier → List (δ 0).carrier :=
  (sortRef isa).apply δ

end
end Silmaril.Logic.Lem.Library.Lists.Sorting.Literal
