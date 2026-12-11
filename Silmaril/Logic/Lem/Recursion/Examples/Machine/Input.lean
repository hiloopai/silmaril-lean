module

public import Silmaril.Logic.Lem.Shallow.Notation
public import Silmaril.Logic.Lem.Shallow.Batch
import all Silmaril.Logic.Lem.Shallow.Notation

/-! # Four original recursive functions in the PPC memory model -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Examples.Machine
open scoped Shallow
set_option maxRecDepth 60000

/-- Lem revision 3802cb04b53d5f1096a464e51ecbfb2a750a7ccd.
The declarations are library excerpts. The re-export and a conflicting
List.take are local fixtures. See NOTICES/Lem/LICENSE. -/
def imports := lem_files% [
  "bool.lem" => "val not : bool -> bool
let not b = match b with
  | true -> false
  | false -> true
end",
  "basic_classes.lem" => "open import Bool
class ( Eq 'a )\x20
  val (=) [`isEqual`] : 'a -> 'a -> bool
  val (<>) [`isInequal`] : 'a -> 'a -> bool
end
val unsafe_structural_equality : forall 'a. 'a -> 'a -> bool
declare hol      target_rep function unsafe_structural_equality = infix `=`
declare isabelle target_rep function unsafe_structural_equality = infix `=`
val unsafe_structural_inequality : forall 'a. 'a -> 'a -> bool
let unsafe_structural_inequality x y = not (unsafe_structural_equality x y)
default_instance forall 'a. (Eq 'a)\x20
  let (=) = unsafe_structural_equality
  let (<>) = unsafe_structural_inequality
end
let inline {hol;isabelle} (=)  = unsafe_structural_equality
type ordering = LT | EQ | GT
class ( SetType 'a )\x20
  val {ocaml;coq} setElemCompare : 'a -> 'a -> ordering
end",
  "maybe.lem" => "type maybe 'a =\x20
  | Nothing
  | Just of 'a",
  "list.lem" => "val (::) : forall 'a. 'a -> list 'a -> list 'a
val reverseAppend : forall 'a. list 'a -> list 'a -> list 'a (* originally named rev_append *)
let rec reverseAppend l1 l2 = match l1 with\x20
                                | [] -> l2
                                | x :: xs -> reverseAppend xs (x :: l2)
                               end
val reverse : forall 'a. list 'a -> list 'a (* originally named rev *)
let reverse l = reverseAppend l []\x20
let take y = y",
  "num.lem" => "class inline ( Numeral 'a )\x20
  val fromNumeral : numeral -> 'a\x20
end
class ( NumAdd 'a )\x20
  val (+) [`numAdd`] : 'a -> 'a -> 'a
end
class ( NumMinus 'a )\x20
  val (-) [`numMinus`] : 'a -> 'a -> 'a
end
val natFromNumeral : numeral -> nat
instance (Numeral nat)
  let fromNumeral n = natFromNumeral n
end
val natAdd : nat -> nat -> nat
instance (NumAdd nat)
  let (+) = natAdd
end
val natMinus : nat -> nat -> nat
instance (NumMinus nat)
  let (-) = natMinus
end",
  "set.lem" => "open import Basic_classes
val (union) : forall 'a. SetType 'a => set 'a -> set 'a -> set 'a
declare hol      target_rep function (union) = infix `UNION`
declare isabelle target_rep function (union) = infix `\\<union>`
val isSubsetOf : forall 'a. SetType 'a => set 'a -> set 'a -> bool
declare hol      target_rep function isSubsetOf = infix `SUBSET`
declare isabelle target_rep function isSubsetOf = infix `\\<subseteq>`
let inline (subset) = isSubsetOf",
  "pervasives_extra.lem" => "include import Basic_classes List Maybe Num Set"]

/-- Lines 1, 49–58, 98–105, 158–162 and 191–196 of
examples/ppcmem-model/machineDefUtils.lem. -/
def utils := lem_files% [
  "machineDefUtils.lem" => "open import Pervasives_extra
let rec opt_map (f:'a -> maybe 'b) (al : list 'a) : list 'b=
  match al with
  | [] -> []
  | a :: al' ->
      let fal' = opt_map f al' in
      match f a with
      | Just a' -> a' :: fal'
      | Nothing -> fal'
      end
  end
let rec fix (bound : nat) (f : set 'a -> set 'a) (x : set 'a) : set 'a =
  match bound with
  | 0 ->  x
  | bound' + 1 ->\x20
      let fx = f x in
      if fx subset x then x
      else fix bound' f (fx union x)
  end
let rec pos_in' l e (acc : nat) =
       match l with
       | [] -> Nothing
       | e1::l' -> if e = e1 then Just acc else pos_in' l' e (acc+1)
       end
let rec take (n : nat) l acc =\x20
  if n = 0 then (reverse acc, l) else
  match l with\x20
  | [] -> (reverse acc, l)
  | h :: t -> take (n - 1) t (h :: acc)
  end"]

def inputs := imports.append utils
def sources := (fun {ss} (_ : Shallow.Parsed ss) => ss) inputs

end Silmaril.Logic.Lem.Recursion.Examples.Machine
