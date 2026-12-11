module

public import Silmaril.Logic.Lem.Library.Strings.Source.Display
import all Init.Data.String.Defs
import all Silmaril.Logic.Lem.Library.Strings.Source.Display
import all Silmaril.Logic.Lem.Library.Strings.Source.Defs
import all Silmaril.Logic.Lem.Shallow.Notation
import all Silmaril.Logic.Lem.Classes.Adapter.Defs

/-! # The list formatter and Show dictionary

Original class, string and list instances and formatter bodies from
Lem 3802cb0, library/show.lem. The link uses the List and String slices
and combined adapters of Source.Display. See NOTICES/Lem/LICENSE. -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Strings.ListDisplay
open Core Shallow
open Scalar (string)
set_option maxRecDepth 40000

def files := lem_files% [
  "show.lem" => "open import String
class (Show 'a)
  val show: 'a -> string
end

instance (Show string)
  let show s = \"\\\"\" ^ s ^ \"\\\"\"
end

val stringFromListAux : forall 'a. ('a -> string) -> list 'a -> string
let rec stringFromListAux showX x =
  match x with
    | [] -> \"\"
    | x::xs' ->
      match xs' with
      | [] -> showX x
      | _ -> showX x ^ \"; \" ^ stringFromListAux showX xs'
      end
  end

val stringFromList : forall 'a. ('a -> string) -> list 'a -> string
let stringFromList showX xs =
  \"[\" ^ stringFromListAux showX xs ^ \"]\"

instance forall 'a. Show 'a => (Show (list 'a))
  let show xs = stringFromList show xs
end",
  "use.lem" => "open import String Show
val quotedList : list string -> string
let quotedList xs = show xs"]

variable (t : Surface.Target) (on : t = .hol ∨ t = .isabelle)

def linked := files.after (Source.before t on) (Source.classPolicy t).hooks
  (by rcases on with rfl | rfl <;> lem_rfl)

theorem linked_ok :
    Elaboration.linkAfter (Source.classPolicy t).hooks (Source.before t on).development files.val =
      .ok (linked t on).development :=
  files.after_ok (Source.before t on) (by rcases on with rfl | rfl <;> lem_rfl)

abbrev scheme : Scheme := ⟨1, .arr (.arr (.param 0) string) (.arr (.list (.param 0)) string)⟩

def aux := (value? (linked t on).development ["Show", "stringFromListAux"] scheme).get
  (by rcases on with rfl | rfl <;> lem_rfl)

def display := (value? (linked t on).development ["Show", "stringFromList"] scheme).get
  (by rcases on with rfl | rfl <;> lem_rfl)

def client := (value? (linked t on).development ["Use", "quotedList"] ⟨0, .arr (.list string) string⟩).get
  (by rcases on with rfl | rfl <;> lem_rfl)

abbrev Bytes := List UInt8

/-- Decimal character codes for brackets, semicolon, space and quote. -/
def formatted (xs : List Bytes) : Bytes :=
  [91] ++ [59, 32].intercalate (xs.map (fun s => 34 :: (s ++ [34]))) ++ [93]

/-- Observation only. Both dictionaries are filled by their source instances. -/
def spec : Numbers.Op Source.D := ⟨"Use", "quotedList", .arr (.list string) string, formatted⟩

end Silmaril.Logic.Lem.Library.Strings.ListDisplay
