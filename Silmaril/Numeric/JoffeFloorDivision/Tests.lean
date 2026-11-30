module

import Silmaril.Numeric.JoffeFloorDivision.Thms

namespace Silmaril.Numeric.JoffeFloorDivision

private def profiles : List Profile :=
  [.remainderCorrection, .productCorrection, .signedDivisorCorrection, .granlundMontgomery,
   .xor, .robisonV1, .robisonV2, .signSelected]

-- Input, floor quotient and normalized remainder.
private def vectors : List (Int × Int × Int) :=
  [ (-9223372036854775808, -106751991167301, 30592)
  , (-9223372036854775807, -106751991167301, 30593)
  , (-9223372036854720001, -106751991167301, 86399)
  , (-9223372036854720000, -106751991167300, 0)
  , (-9223372036854719999, -106751991167300, 1)
  , (-172801, -3, 86399), (-172800, -2, 0), (-172799, -2, 1)
  , (-86401, -2, 86399), (-86400, -1, 0), (-86399, -1, 1)
  , (-1, -1, 86399), (0, 0, 0), (1, 0, 1)
  , (86399, 0, 86399), (86400, 1, 0), (86401, 1, 1)
  , (9223372036854719999, 106751991167299, 86399)
  , (9223372036854720000, 106751991167300, 0)
  , (9223372036854720001, 106751991167300, 1)
  , (9223372036854775806, 106751991167300, 55806)
  , (9223372036854775807, 106751991167300, 55807) ]

private def check (entry : Int × Int × Int) : Bool :=
  let (input, q, r) := entry
  let x := BitVec.ofInt 64 input
  let tq := q + (if input < 0 ∧ r ≠ 0 then 1 else 0)
  decide ((truncated x).toInt = tq ∧ (truncatedMulShift x).toInt = tq) &&
    profiles.all (fun p => decide ((quotient p x).toInt = q ∧ (dayRemainder p x).toInt = r))

example : vectors.all check = true := by decide +kernel

end Silmaril.Numeric.JoffeFloorDivision
