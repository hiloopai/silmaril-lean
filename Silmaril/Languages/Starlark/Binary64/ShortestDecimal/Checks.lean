module

import Silmaril.Languages.Starlark.Binary64.ShortestDecimal.Thms
meta import Silmaril.Languages.Starlark.Binary64.ShortestDecimal.Thms

namespace Silmaril.Languages.Starlark.Binary64

open Silmaril.Numeric.Ieee754
open RationalRounding (overflowThreshold roundPositive)

#guard shortestDecimal? 0 == some ⟨false, ⟨0, 0⟩⟩
#guard shortestDecimal? 0x8000000000000000 == some ⟨true, ⟨0, 0⟩⟩
#guard shortestDecimal? 1 == some ⟨false, ⟨5, -324⟩⟩
#guard shortestDecimal? 0x0010000000000000 == some ⟨false, ⟨22250738585072014, -324⟩⟩
#guard shortestDecimal? 0x7fefffffffffffff == some ⟨false, ⟨17976931348623157, 292⟩⟩
#guard ([0x7ff0000000000000, 0xfff0000000000000, 0x7ff0000000000001, 0xfff8000000000001] : List UInt64).all
  fun word => (shortestDecimal? word).isNone

-- Equal-distance decimal candidates, choosing even down and even up on the selected grid.
#guard shortestDecimal? 0x3ff0000800000000 == some ⟨false, ⟨10000076293945312, -16⟩⟩
#guard shortestDecimal? 0x3ff0001800000000 == some ⟨false, ⟨10000228881835938, -16⟩⟩

private def midpoint (even odd : UInt64) (query : ℚ) : Bool :=
  (magnitudeRoundtripCell even).accepts query && !(magnitudeRoundtripCell odd).accepts query &&
    roundPositive query == even

#guard midpoint 0 1 ((magnitudeRoundtripCell 0).upper)
#guard midpoint 2 1 ((magnitudeRoundtripCell 2).lower)
#guard midpoint 0x0010000000000000 0x000fffffffffffff ((magnitudeRoundtripCell 0x0010000000000000).lower)
#guard midpoint 0x3ff0000000000000 0x3fefffffffffffff ((magnitudeRoundtripCell 0x3ff0000000000000).lower)
#guard midpoint 0x3ff0000000000000 0x3ff0000000000001 ((magnitudeRoundtripCell 0x3ff0000000000000).upper)
#guard midpoint 0x7feffffffffffffe 0x7fefffffffffffff ((magnitudeRoundtripCell 0x7feffffffffffffe).upper)
#guard !(magnitudeRoundtripCell 0x7fefffffffffffff).accepts overflowThreshold &&
  roundPositive overflowThreshold == 0x7ff0000000000000

end Silmaril.Languages.Starlark.Binary64
