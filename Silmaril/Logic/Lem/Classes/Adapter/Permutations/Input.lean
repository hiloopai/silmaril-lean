module

public import Silmaril.Logic.Lem.Recursion.Spine.Ordered.Qualified.Lists.Input
import all Silmaril.Logic.Lem.Shallow.Standard

/-! # The four unsigned list functions in OCaml Light -/

@[expose] public section
namespace Silmaril.Logic.Lem.Classes.Adapter.Permutations
open Recursion.Spine.Ordered.Qualified.Lists (files operations bare)
open scoped Shallow
set_option maxRecDepth 60000

/-- The client body and equality excerpts are from reMs Lem
3802cb04b53d5f1096a464e51ecbfb2a750a7ccd. See NOTICES/Lem/LICENSE.
Use simple recursive map, append and concat in this kernel example. -/
def program := lem_files% [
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
let elem = elemBy (=)
val listEqual : forall 'a. Eq 'a => list 'a -> list 'a -> bool
val listEqualBy : forall 'a. ('a -> 'a -> bool) -> list 'a -> list 'a -> bool

let rec listEqualBy eq l1 l2 = match (l1,l2) with
  | ([], []) -> true
  | ([], (_::_)) -> false
  | ((_::_), []) -> false
  | (x::xs, y :: ys) -> (eq x y && listEqualBy eq xs ys)
end
declare termination_argument listEqualBy = automatic

let inline listEqual = listEqualBy (=)
instance forall 'a. Eq 'a => (Eq (list 'a))
  let (=) = listEqual
  let (<>) l1 l2 = not (listEqual l1 l2)
end
val map : forall 'a 'b. ('a -> 'b) -> list 'a -> list 'b
let rec map f l = match l with [] -> [] | x::xs -> f x::map f xs end
val append : forall 'a. list 'a -> list 'a -> list 'a
let rec append l r = match l with [] -> r | x::xs -> x :: append xs r end
val concat : forall 'a. list (list 'a) -> list 'a
let rec concat ls = match ls with [] -> [] | l::ls' -> append l (concat ls') end",
  "caml_typedef.lem" => "open import List Bool Basic_classes
let rec list_distinct xs =\x20
  match xs with
    | [] -> true
    | [x] -> true
    | x::xs -> not(List.elem x xs) && list_distinct xs
  end

(* insert x at all positions into l and return the list of results *)
let rec insert x l = match l with
| [] -> [ [x] ]
| a::m -> (x::l) :: (List.map (fun y -> a::y) (insert x m))
end

(* list of all permutations of l *)
let rec perms l = match l with
| a::m -> List.concat (List.map (insert a) (perms m))
| _ -> [l]
end
(* nb this is very inefficient *)
let rec list_perm xs ys = List.elem xs (perms ys)"]

def sources := files operations ++ files bare ++ files program

def input : Shallow.Parsed sources := (operations.append bare).append program

end Silmaril.Logic.Lem.Classes.Adapter.Permutations
