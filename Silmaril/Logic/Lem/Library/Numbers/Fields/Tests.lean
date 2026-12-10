module

import Silmaril.Logic.Lem.Library.Numbers.Fields.Examples
meta import Silmaril.Logic.Lem.Library.Numbers.Rational
meta import Silmaril.Logic.Lem.Shallow.Defs

/-! # Executable rational probes -/

namespace Silmaril.Logic.Lem.Library.Numbers.Tests
open Core Elaboration

private def fractions := ("num.lem", "
type integer type rational
val rationalFromInteger : integer -> rational
val rationalDiv : rational -> rational -> rational
val rationalNumerator : rational -> integer
val rationalDenominator : rational -> integer
let divide n d = rationalDiv (rationalFromInteger n) (rationalFromInteger d)
let num x = rationalNumerator x
let den x = rationalDenominator x")

private def probe (p : Profile) (z : p.choice Rat) : Option Bool :=
  let C := Rational.catalogue p z .unit
  let hooks := (C.adapter.combine (Adapter.adapter p.target (FixedTypes.extend (Rational.extend .unit))) rfl).hooks
  (linkSourcesWith _ (Rational.types .unit) hooks [fractions]).toOption.bind fun b => do
    let get (x : String) (a : Ty 0) : Option (@Val _ (Rational.types .unit) Fin.elim0 a) :=
      (Shallow.value? b.development ["Num", x] ⟨0, a⟩).map fun v => v.apply Fin.elim0
    let div : Int → Int → Rat ← get "divide" (.arr Scalar.integer (.arr Scalar.integer Rational.ty))
    let num : Rat → Int ← get "num" (.arr Rational.ty Scalar.integer)
    let den : Rat → Int ← get "den" (.arr Rational.ty Scalar.integer)
    return num (div 9 (-6)) == -3 && den (div 9 (-6)) == 2 && den (div 0 7) == 1 &&
      div 5 0 == Rational.divide p z 5 0

#guard probe (.hol id id) 3 == some true
#guard probe .isabelle () == some true

end Silmaril.Logic.Lem.Library.Numbers.Tests
