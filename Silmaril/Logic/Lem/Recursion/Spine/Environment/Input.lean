module

public import Silmaril.Logic.Lem.Shallow.Standard
import all Silmaril.Logic.Lem.Shallow.Standard

/-! # OCaml Light list equations with an observable environment shift -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Spine.Environment
open scoped Shallow

/-- The two recursive declarations are unchanged from caml_typedef.lem
1322–1332 at 3802cb04b53d5f1096a464e51ecbfb2a750a7ccd.
See NOTICES/Lem/LICENSE. The small binding type and the observable
shiftEB are specific to this example. -/
def input := lem_files% [
  "num.lem" => "class inline (Numeral 'a) val fromNumeral : numeral -> 'a end
val natFromNumeral : numeral -> nat
instance (Numeral nat) let fromNumeral n = natFromNumeral n end
val natAdd : nat -> nat -> nat
class (NumAdd 'a) val (+) : 'a -> 'a -> 'a end
instance (NumAdd nat) let (+) = natAdd end",
  "list.lem" => "val (::) : forall 'a. 'a -> list 'a -> list 'a",
  "caml_typedef.lem" => "open import List Num
type environment_binding = EB_tv | EB_l of nat
val shiftEB : nat -> nat -> environment_binding -> environment_binding
let shiftEB m n eb = match eb with EB_tv -> EB_l m | EB_l k -> EB_l (m + n + k) end
let rec
num_tv [] = (0:nat)
and
num_tv (EB_tv::E) = 1 + num_tv E
and
num_tv (EB::E) = num_tv E

let rec
shiftE m n [] = []
and
shiftE m n (EB::E) = shiftEB (m + num_tv E) n EB::shiftE m n E"]

def sources : Elaboration.Sources := (fun {ss} (_ : Shallow.Parsed ss) => ss) input

def target (isa : Bool) : Surface.Target := if isa then .isabelle else .hol

end Silmaril.Logic.Lem.Recursion.Spine.Environment
