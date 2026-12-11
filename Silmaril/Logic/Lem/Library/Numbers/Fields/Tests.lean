module

import Silmaril.Logic.Lem.Library.Numbers.Fields.Examples
import Silmaril.Logic.Lem.Library.Numbers.Fields.Fractions
meta import Silmaril.Logic.Lem.Library.Numbers.Fields.Fractions

/-! # Executable probes of the same declarations used by the kernel replay -/

namespace Silmaril.Logic.Lem.Library.Numbers.Tests
open Rational.Examples

private def probe (p : Profile) (z : p.choice Rat) : Bool :=
  let x := fraction p z 9 (-6)
  numerator p z x == -3 && denominator p z x == 2 &&
    denominator p z (fraction p z 0 7) == 1

#guard probe (.hol id id) 3
#guard probe .isabelle ()
#guard fraction (.hol id id) 3 5 0 == 15
#guard Rational.holCons 3 5 0 == 3
#guard fraction .isabelle () 5 0 == 0

end Silmaril.Logic.Lem.Library.Numbers.Tests
