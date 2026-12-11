module

public import Silmaril.Logic.Lem.Library.Strings.Source.Display
import all Init.Data.String.Defs
import all Silmaril.Logic.Lem.Library.Strings.Source.Display
import all Silmaril.Logic.Lem.Library.Strings.Source.Defs
import all Silmaril.Logic.Lem.Shallow.Notation
import all Silmaril.Logic.Lem.Classes.Adapter.Defs

/-! # The original pair formatter and two mixed-type Show clients

Class and instances from Lem 3802cb0, library/show.lem. The clients
resolve the two method arguments in opposite orders. See NOTICES/Lem/LICENSE.
-/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Strings.PairDisplay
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

val stringFromPair : forall 'a 'b. ('a -> string) -> ('b -> string) -> ('a * 'b) -> string
let stringFromPair showX showY (x,y) =
  \"(\" ^ showX x ^ \", \" ^ showY y ^ \")\"

instance forall 'a 'b. Show 'a, Show 'b => (Show ('a * 'b))
  let show = stringFromPair show show
end

instance (Show bool)
  let show b = if b then \"true\" else \"false\"
end",
  "use.lem" => "open import String Show
val stringBool : string * bool -> string
let stringBool p = show p
val boolString : bool * string -> string
let boolString p = show p"]

variable (t : Surface.Target) (on : t = .hol ∨ t = .isabelle)

def linked := files.after (Source.before t on) (Source.classPolicy t).hooks
  (by rcases on with rfl | rfl <;> lem_rfl)

theorem linked_ok :
    Elaboration.linkAfter (Source.classPolicy t).hooks (Source.before t on).development files.val =
      .ok (linked t on).development :=
  files.after_ok (Source.before t on) (by rcases on with rfl | rfl <;> lem_rfl)

abbrev scheme : Scheme :=
  ⟨2, .arr (.arr (.param 0) string) (.arr (.arr (.param 1) string)
    (.arr (.prod (.param 0) (.param 1)) string))⟩

def display := (value? (linked t on).development ["Show", "stringFromPair"] scheme).get
  (by rcases on with rfl | rfl <;> lem_rfl)

def stringBool := (value? (linked t on).development ["Use", "stringBool"] ⟨0, .arr (.prod string .bool) string⟩).get
  (by rcases on with rfl | rfl <;> lem_rfl)

def boolString := (value? (linked t on).development ["Use", "boolString"] ⟨0, .arr (.prod .bool string) string⟩).get
  (by rcases on with rfl | rfl <;> lem_rfl)

abbrev Bytes := List UInt8

def boolText (b : Bool) : Bytes :=
  if b then [116, 114, 117, 101] else [102, 97, 108, 115, 101]

def format (x y : Bytes) : Bytes := [40] ++ x ++ [44, 32] ++ y ++ [41]

def stringBoolSpec : Numbers.Op Source.D :=
  ⟨"Use", "stringBool", .arr (.prod string .bool) string, fun (p : Bytes × Bool) =>
    format (Source.quoted.value p.1) (boolText p.2)⟩

def boolStringSpec : Numbers.Op Source.D :=
  ⟨"Use", "boolString", .arr (.prod .bool string) string, fun (p : Bool × Bytes) =>
    format (boolText p.1) (Source.quoted.value p.2)⟩

end Silmaril.Logic.Lem.Library.Strings.PairDisplay
