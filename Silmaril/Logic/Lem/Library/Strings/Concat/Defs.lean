module

public import Silmaril.Logic.Lem.Shallow.Standard
public import Silmaril.Logic.Lem.Library.Numbers.Thms
import all Silmaril.Logic.Lem.Shallow.Standard
import all Silmaril.Logic.Lem.Directives.Linker.Declaration

/-! # Both concatenations under Lem's Standard policy

Source excerpts from Lem 3802cb0, library/{list,string,string_extra}.lem.
The import headers are reduced to the dependencies of these bodies. See NOTICES/Lem/LICENSE. -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Strings.Concat
open Core Shallow
open Scalar (string)
set_option maxRecDepth 40000

def files := lem_files% [
  "list.lem" => "val (::) : forall 'a. 'a -> list 'a -> list 'a
val (++) : forall 'a. list 'a -> list 'a -> list 'a (* originally append *)
let rec (++) xs ys = match xs with
                     | [] -> ys
                     | x :: xs' -> x :: (xs' ++ ys)
                   end
val foldr : forall 'a 'b. ('a -> 'b -> 'b) -> 'b -> list 'a -> 'b (* originally foldr with different argument order *)
let rec foldr f b l = match l with
  | []      -> b
  | x :: xs -> f x (foldr f b xs)
end",
  "string.lem" => "open import List
val toCharList : string -> list char
val toString : list char -> string
val (^) [`stringAppend`] : string -> string -> string
let inline stringAppend x y = (toString ((toCharList x) ++ (toCharList y)))
val concat : string -> list string -> string
let rec concat sep ss =
  match ss with
    | [] -> \"\"
    | s :: ss' ->
      match ss' with
      | [] -> s
      | _ -> s ^ sep ^ concat sep ss'
      end
  end",
  "string_extra.lem" => "open import String List
val stringConcat : list string -> string
let stringConcat s =
  List.foldr (^) \"\" s

declare hol      target_rep function stringConcat = `CONCAT`"]

variable (t : Surface.Target) (on : t = .hol ∨ t = .isabelle)

def linked := files.standard t (by rcases on with rfl | rfl <;> lem_rfl)

theorem linked_ok : Standard.linkSources t _ = .ok (linked t on) :=
  files.standard_ok (by rcases on with rfl | rfl <;> lem_rfl)

abbrev Bytes := List UInt8

/-- Observation specifications. Neither operation is installed over a source body. -/
def separated (base : TypeModel) : Numbers.Op (Scalar.types base) :=
  ⟨"String", "concat", .arr string (.arr (.list string) string), @List.intercalate UInt8⟩

def flat (base : TypeModel) : Numbers.Op (Scalar.types base) :=
  ⟨"String_extra", "stringConcat", .arr (.list string) string, @List.flatten UInt8⟩

def concatRef := (value? (linked t on).development ["String", "concat"] (separated .unit).scheme).get
  (by rcases on with rfl | rfl <;> lem_rfl)

def flatRef := (value? (linked t on).development ["String_extra", "stringConcat"] (flat .unit).scheme).get
  (by rcases on with rfl | rfl <;> lem_rfl)

theorem types_eq : (linked t on).development.world.types = Scalar.types (linked t on).prepared.types :=
  (linked t on).development.files.extension.types_eq.trans (linked t on).prepared.scalars.eq_types.symm

def concat : Bytes → List Bytes → Bytes :=
  cast (congrArg (fun T => @Val _ T Fin.elim0 (separated .unit).ty) (types_eq t on))
    ((linked t on).development.world.runtime _ (concatRef t on).symbol Fin.elim0)

def stringConcat : List Bytes → Bytes :=
  cast (congrArg (fun T => @Val _ T Fin.elim0 (flat .unit).ty) (types_eq t on))
    ((linked t on).development.world.runtime _ (flatRef t on).symbol Fin.elim0)

end Silmaril.Logic.Lem.Library.Strings.Concat
