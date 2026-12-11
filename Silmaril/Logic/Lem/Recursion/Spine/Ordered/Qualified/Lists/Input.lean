module

public import Silmaril.Logic.Lem.Shallow.Standard
public import Silmaril.Logic.Lem.Shallow.Batch
import all Silmaril.Logic.Lem.Shallow.Standard

/-! # Original class-constrained recursion in the List library -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Spine.Ordered.Qualified.Lists
open Core
open scoped Shallow

/-- Excerpts from bool.lem, basic_classes.lem and list.lem at
3802cb04b53d5f1096a464e51ecbfb2a750a7ccd. See NOTICES/Lem/LICENSE. -/
def operations := lem_files% [
  "bool.lem" => "val not : bool -> bool
let not b = match b with
  | true -> false
  | false -> true
end
val (&&) [`and`] : bool -> bool -> bool
let (&&) b1 b2 = match (b1, b2) with
  | (true, true) -> true
  | _ -> false
end
val (||) [`or`] : bool -> bool -> bool
let (||) b1 b2 = match (b1, b2) with
  | (false, false) -> false
  | _ -> true
end"]

def bare := lem_files% [
  "basic_classes.lem" => "class ( Eq 'a )\x20
  val (=) [`isEqual`] : 'a -> 'a -> bool
  val (<>) [`isInequal`] : 'a -> 'a -> bool
end"]

def structural := lem_files% [
  "basic_classes.lem" => "class ( Eq 'a )\x20
  val (=) [`isEqual`] : 'a -> 'a -> bool
  val (<>) [`isInequal`] : 'a -> 'a -> bool
end
val unsafe_structural_equality : forall 'a. 'a -> 'a -> bool
declare hol      target_rep function unsafe_structural_equality = infix `=`
declare isabelle target_rep function unsafe_structural_equality = infix `=`
let inline {hol;isabelle} (=)  = unsafe_structural_equality"]

def definitions := lem_files% [
  "list.lem" => "open import Bool Basic_classes
val foldl : forall 'a 'b. ('a -> 'b -> 'a) -> 'a -> list 'b -> 'a (* originally foldl *)

let rec foldl f b l = match l with
  | []      -> b
  | x :: xs -> foldl f (f b x) xs
end
declare termination_argument foldl = automatic
val any : forall 'a. ('a -> bool) -> list 'a -> bool (* originally exist *)
let any P l = foldl (fun r e -> P e || r) false l
val isPrefixOf : forall 'a. Eq 'a => list 'a -> list 'a -> bool
let rec isPrefixOf l1 l2 = match (l1, l2) with
  | ([], _) -> true
  | (_::_, []) -> false
  | (x::xs, y::ys) -> (x = y) && isPrefixOf xs ys
end
declare termination_argument isPrefixOf = automatic

declare hol      target_rep function isPrefixOf = `isPREFIX`
val elem : forall 'a. Eq 'a => 'a -> list 'a -> bool
val elemBy : forall 'a. ('a -> 'a -> bool) -> 'a -> list 'a -> bool

let elemBy eq e l = any (eq e) l
let elem = elemBy (=)
val allDistinct : forall 'a. Eq 'a => list 'a -> bool
let rec allDistinct l =\x20
  match l with
    | [] -> true
    | (x::l') -> not (elem x l') && allDistinct l'
  end
declare termination_argument allDistinct = automatic

declare hol target_rep function allDistinct = `ALL_DISTINCT`"]

def files {ss} (_p : Shallow.Parsed ss) := ss

def sources (inlineEq : Bool) : Elaboration.Sources :=
  files operations ++ (if inlineEq then files structural else files bare) ++ files definitions

def inputs : (inlineEq : Bool) → Shallow.Parsed (sources inlineEq)
  | false => (operations.append bare).append definitions
  | true => (operations.append structural).append definitions

def target (isa : Bool) : Surface.Target := if isa then .isabelle else .hol

end Silmaril.Logic.Lem.Recursion.Spine.Ordered.Qualified.Lists
