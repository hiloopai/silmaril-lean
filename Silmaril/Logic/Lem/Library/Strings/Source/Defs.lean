module

public import Silmaril.Logic.Lem.Library.Adapter.Defs
public import Silmaril.Logic.Lem.Recursion.Source.Hooks
public import Silmaril.Logic.Lem.Pattern.Linker.Defs
public import Silmaril.Logic.Lem.Directives.Linker.Hooks
public import Silmaril.Logic.Lem.Shallow.Notation
import all Silmaril.Logic.Lem.Shallow.Notation
import all Silmaril.Logic.Lem.Pattern.Resolver.Defs

/-! # The original append, constructor and case equations in Lem 3802cb0

Excerpts from library/{list,string}.lem. See NOTICES/Lem/LICENSE.
-/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Strings.Source
open Core Shallow
open Scalar (char string)
set_option maxRecDepth 40000

def files := lem_files% [
  "list.lem" => "val (::) : forall 'a. 'a -> list 'a -> list 'a
val (++) : forall 'a. list 'a -> list 'a -> list 'a (* originally append *)
let rec (++) xs ys = match xs with
                     | [] -> ys
                     | x :: xs' -> x :: (xs' ++ ys)
                   end",
  "string.lem" => "open import List
val toCharList : string -> list char
val toString : list char -> string
val (^) [`stringAppend`] : string -> string -> string
let inline stringAppend x y = (toString ((toCharList x) ++ (toCharList y)))
val string_case : forall 'a. string -> 'a -> (char -> string -> 'a) -> 'a

let string_case s c_empty c_cons =
  match (toCharList s) with
    | [] -> c_empty
    | c :: cs -> c_cons c (toString cs)
  end
val empty_string : string
let inline empty_string = \"\"
val cons_string : char -> string -> string
let inline cons_string c s = toString (c :: toCharList s)"]

abbrev D := Scalar.types TypeModel.unit

def policy (t : Surface.Target) :=
  let lib := (Adapter.adapter t .unit).combine (Recursion.Source.adapter t D) rfl
  (lib.combine (Pattern.Linker.adapter t D) rfl).combine
    (Directives.Linker.adapter t D) rfl

variable (t : Surface.Target) (on : t = .hol ∨ t = .isabelle)

def dev := files.link _ D (policy t).hooks (by rcases on with rfl | rfl <;> lem_rfl)

def appendRef := (value? (dev t on).development ["String", "stringAppend"] ⟨0, string.arr (string.arr string)⟩).get
  (by rcases on with rfl | rfl <;> lem_rfl)

def append : List UInt8 → List UInt8 → List UInt8 := (appendRef t on).apply Fin.elim0

def emptyRef := (value? (dev t on).development ["String", "empty_string"] ⟨0, string⟩).get
  (by rcases on with rfl | rfl <;> lem_rfl)

def consRef := (value? (dev t on).development ["String", "cons_string"] ⟨0, char.arr (string.arr string)⟩).get
  (by rcases on with rfl | rfl <;> lem_rfl)

def caseRef := (value? (dev t on).development ["String", "string_case"]
  ⟨1, string.arr (.arr (.param 0) ((char.arr (string.arr (.param 0))).arr (.param 0)))⟩).get
  (by rcases on with rfl | rfl <;> lem_rfl)

end Silmaril.Logic.Lem.Library.Strings.Source
