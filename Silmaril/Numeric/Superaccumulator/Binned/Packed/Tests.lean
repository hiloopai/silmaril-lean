module

import Silmaril.Numeric.Superaccumulator.Binned.Packed.Thms
import Silmaril.Numeric.Ieee754.Precision.Binary.Thms

/-! Kernel checks of packed boundaries and composition with the IEEE precision theorem. -/

namespace Silmaril.Numeric.Superaccumulator.Binned

open Ieee754

private def tiny : Binary64 := ⟨1#_⟩
private def maxSub : Binary64 := ⟨0x000fffffffffffff#_⟩
private def minNormal : Binary64 := ⟨0x0010000000000000#_⟩
private def largest : Binary64 := ⟨0x7fefffffffffffff#_⟩
private def inf : Binary64 := ⟨0x7ff0000000000000#_⟩
private def snan : Binary64 := ⟨0xfff0000000000001#_⟩
private def qnan : Binary64 := ⟨0x7ff8000000000000#_⟩

example : (sum? ([] : List Binary64)).map grid = some 0 := by decide +kernel
example : (dot? ([] : List (Binary64 × Binary64))).map grid = some 0 := by decide +kernel
example : (sum? [(0 : Binary64), -0]).map (·.toList) = some [(0, ⟨2, 0⟩)] := by
  decide +kernel
example : (sum? [-maxSub, minNormal]).map (·.toList) = some [(0, ⟨2, 1⟩)] := by
  decide +kernel
example : unpack? (-largest) = some ⟨2045, -(2 ^ 53 - 1)⟩ := by decide +kernel
example : (sum? [largest, tiny, -largest]).map grid = some 1 := by decide +kernel

-- The two large products cancel. The exact residual is the square of the least quantum.
example : product? largest largest = some ⟨4090, (2 ^ 53 - 1) ^ 2⟩ := by decide +kernel
example : (dot? [(largest, largest), (tiny, tiny), (-largest, largest)]).map grid =
    some 1 := by decide +kernel

-- A normal product carries a low bit lost by binary64 multiplication.
private def above : Binary64 := ⟨0x3ff0000000000001#_⟩
private def below : Binary64 := ⟨0x3feffffffffffffe#_⟩
example : (dot? [(above, below), (-1, 1)]).map (scaled (quantum .binary64 ^ 2)) =
    some (-1 / 2 ^ 104) := by decide +kernel

example : (sum? [tiny, -inf]).isNone := by decide +kernel
example : (sum? [qnan]).isNone := by decide +kernel
example : (dot? [(0, inf)]).isNone := by decide +kernel
example : (dot? [(snan, 0)]).isNone := by decide +kernel

example : unpack? (⟨0x7bff#_⟩ : Binary16) = some ⟨29, 2047⟩ := by decide +kernel
example : unpack? (⟨0xfb#_⟩ : Float8E5M2) = some ⟨29, -7⟩ := by decide +kernel

-- One nearest-even rounding of an in-range exact dot uses the existing IEEE theorem.
example {F : Std.Interchange} {xs : List (Binary F × Binary F)} {a : Acc} {q : ℚ}
    (ha : dot? xs = some a) (hq : (xs.mapM exactProduct?).map List.sum = some q)
    (hm : |q| ≤ F.fmt.maxFinite) :
    let s := decide (q < 0)
    let r := Precision.nearest F.fmt s |q|
    (Binary.ofRatWith (F := F) .nearestTiesToEven (scaled (quantum F ^ 2) a)).value.datum =
      .fin s r ∧ |r - abs q| ≤ Precision.errorBound F.fmt |q| := by
  have e := dot_exact xs
  rw [ha, hq, Option.map_some, Option.some.injEq] at e
  rw [e]
  exact Precision.ofRatWith_error q hm

end Silmaril.Numeric.Superaccumulator.Binned
