module

public import Silmaril.Logic.Lem.Shallow.Notation
import all Silmaril.Logic.Lem.Shallow.Notation

/-! # Selected recursive declarations from List_extra and their imports -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Spine.Ordered.ListExtra
open Core Elaboration
open scoped Shallow
set_option maxRecDepth 40000

/-- Library excerpts at 3802cb04b53d5f1096a464e51ecbfb2a750a7ccd.
Only the two imports used by the selected bodies are needed.
See NOTICES/Lem/LICENSE. -/
def inputs := lem_files% [
  "list.lem" => "val (::) : forall 'a. 'a -> list 'a -> list 'a",
  "assert_extra.lem" => "val failwith: forall 'a. string -> 'a",
  "list_extra.lem" => "open import List Assert_extra
val last : forall 'a. list 'a -> 'a
let rec last l = match l with | [x] -> x | x1::x2::xs -> last (x2 :: xs) | [] -> failwith \"List_extra.last of empty list\" end
declare compile_message last = \"last is only defined on non-empty list and should therefore be avoided. Use matching instead and handle the empty case explicitly.\"
declare hol      target_rep function last = `LAST`
declare isabelle target_rep function last = `List.last`
val init : forall 'a. list 'a -> list 'a
let rec init l = match l with | [x] -> [] | x1::x2::xs -> x1::(init (x2::xs)) | [] -> failwith \"List_extra.init of empty list\" end
declare compile_message init = \"init is only defined on non-empty list and should therefore be avoided. Use matching instead and handle the empty case explicitly.\"
declare hol      target_rep function init = `FRONT`
declare isabelle target_rep function init = `List.butlast`
val zipSameLength : forall 'a 'b. list 'a -> list 'b -> list ('a * 'b)
let rec zipSameLength l1 l2 = match (l1, l2) with
  | (x :: xs, y :: ys) -> (x, y) :: zipSameLength xs ys
  | ([], []) -> []
  | _ -> failwith \"List_extra.zipSameLength of different length lists\"
end
declare termination_argument zipSameLength = automatic
declare compile_message zipSameLength = \"zipSameLength is undefined if the two lists have different lengths\"
declare hol target_rep function zipSameLength l1 l2 = `ZIP` (l1, l2)"]

def sources : Sources := (fun {ss} (_ : Shallow.Parsed ss) => ss) inputs

def excerpt := (sources[2]'(by decide +kernel)).2

end Silmaril.Logic.Lem.Recursion.Spine.Ordered.ListExtra
