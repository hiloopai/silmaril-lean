module

import Silmaril.Logic.Lem.Library.Numbers.Fields.Examples
import Silmaril.Logic.Lem.Library.Numbers.Sites.Thms
import Silmaril.Logic.Lem.Classes.Adapter.Defs
meta import Silmaril.Logic.Lem.Classes.Adapter.Defs
meta import Silmaril.Logic.Lem.Library.Numbers.Sites.Defs
meta import Silmaril.Logic.Lem.Library.Numbers.Rational
meta import Silmaril.Logic.Lem.Shallow.Defs

/-! # Executable rational probes -/

namespace Silmaril.Logic.Lem.Library.Numbers.Tests
open Core Elaboration

private def fractions := ("num.lem", "
class ( NumDivision 'a )
  val (/) [`numDivision`] : 'a -> 'a -> 'a
end
type int type integer type rational
val rationalFromInt : int -> rational
val rationalDiv : rational -> rational -> rational
instance ( NumDivision rational )
  let (/) = rationalDiv
end
val rationalFromFrac : int -> int -> rational
let rationalFromFrac n d = (rationalFromInt n) / (rationalFromInt d)
declare isabelle target_rep function rationalFromFrac n d = (`Fract` n d)
declare hol target_rep function rationalFromFrac n d = (`rat_cons` n d)
val rationalNumerator : rational -> integer
val rationalDenominator : rational -> integer
let num x = rationalNumerator x
let den x = rationalDenominator x")

private def probe (p : Profile) (z : p.choice Rat) : Option Bool :=
  let C := Rational.catalogue p z .unit
  let D := Rational.types .unit
  let scalar := Adapter.adapter p.target (FixedTypes.extend (Rational.extend .unit))
  let rest := (Classes.Adapter.adapter p.target D).combine scalar rfl
  let hooks := ((Sites.adapter C D).combine (C.adapter.combine rest rfl) rfl).hooks
  (linkSourcesWith _ (Rational.types .unit) hooks [fractions]).toOption.bind fun b => do
    let get (x : String) (a : Ty 0) : Option (@Val _ (Rational.types .unit) Fin.elim0 a) :=
      (Shallow.value? b.development ["Num", x] ⟨0, a⟩).map fun v => v.apply Fin.elim0
    let div : Int → Int → Rat ← get "rationalFromFrac" (.arr Scalar.int (.arr Scalar.int Rational.ty))
    let num : Rat → Int ← get "num" (.arr Rational.ty Scalar.integer)
    let den : Rat → Int ← get "den" (.arr Rational.ty Scalar.integer)
    return num (div 9 (-6)) == -3 && den (div 9 (-6)) == 2 && den (div 0 7) == 1 &&
      div 5 0 == Rational.divide p z 5 0

-- Here the ordinary source body gives 15 and its printer would give 3.
#guard probe (.hol id id) 3 == some true
#guard Rational.holCons 3 5 0 == 3
#guard Rational.divide (.hol id id) 3 5 0 == 15
#guard probe .isabelle () == some true

end Silmaril.Logic.Lem.Library.Numbers.Tests
