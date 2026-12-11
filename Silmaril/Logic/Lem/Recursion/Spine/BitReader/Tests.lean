module

import Silmaril.Logic.Lem.Standard.Defs
import Silmaril.Logic.Lem.Library.Word.Bodies.Integer
meta import Silmaril.Logic.Lem.Standard.Defs
meta import Silmaril.Logic.Lem.Library.Word.Bodies.Integer

/-! # Ground inference with patterned heads through the Standard linker -/

namespace Silmaril.Logic.Lem.Recursion.Spine.BitReader.Tests
open Core Library Elaboration

/-- The numeric aliases form a small prelude. The recursive binding
is the existing literal Word excerpt, with no added specification. -/
private def sources : Sources :=
  [("num.lem", "type integer
class inline (Numeral 'a) val fromNumeral : numeral -> 'a end
val integerFromNumeral : numeral -> integer
instance (Numeral integer) let fromNumeral n = integerFromNumeral n end
val integerMult : integer -> integer -> integer
val integerAdd : integer -> integer -> integer
let ( * ) = integerMult
let (+) = integerAdd")] ++
  (Word.Bodies.Text.original Word.Bodies.Text.integerFromBoolListAux).map fun (file, text) =>
    (file, "open import Num\n" ++ text ++ "\ndeclare termination_argument integerFromBoolListAux = automatic")

private def selections := [Surface.Target.hol, .isabelle]

private def run (key : String) (ss : Sources) (t : Surface.Target) : Bool := Id.run do
  let .ok d := Lem.Standard.linkSources t ss | return false
  let some v := Shallow.value? d.development ["Word", key] ⟨0, Word.Bodies.auxTy⟩ | return false
  let h := d.development.files.extension.types_eq.trans d.prepared.scalars.eq_types.symm
  let f : Int → List Bool → Int := d.development.world.runtimeAt h _ v.symbol Fin.elim0
  return f (-3) [true, false] == -10 && f 2 [false, true] == 9 && f 5 [] == 5

private def change (ss : Sources) (x y : String) := ss.map fun (file, text) => (file, text.replace x y)

#guard selections.all (run "integerFromBoolListAux" sources)

-- Move nil between the two cons rows and change the function name.
private def reordered :=
  let ss := change sources "integerFromBoolListAux" "collectBits"
  change (change ss "    | [] -> acc\n" "") "    | (false" "    | [] -> acc\n    | (false"

#guard selections.all (run "collectBits" reordered)

private def rejects (x y : String) : Bool :=
  let ss := change sources x y
  (parseSources ss).isOk && selections.all (fun t => (Lem.Standard.linkSources t ss).toOption.isNone)

-- The empty row cannot certify coverage, descent or a step's result type.
#guard rejects "false ::" "true ::"
#guard rejects "(acc * 2) bl'" "(acc * 2) bl"
#guard rejects "integerFromBoolListAux (acc * 2) bl'" "true"
#guard rejects "(bl : list bool)" "bl"

end Silmaril.Logic.Lem.Recursion.Spine.BitReader.Tests
