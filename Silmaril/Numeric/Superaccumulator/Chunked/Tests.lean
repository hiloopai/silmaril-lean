module

import Silmaril.Numeric.Superaccumulator.Chunked.Thms

/-! Kernel checks on stored patterns, signed limits, reduction order and full-size grids. -/

namespace Silmaril.Numeric.Superaccumulator.Chunked

-- Smallest positive width and a block with no low limbs.
example : sum? 1 0 [] = some (.top 0) := by decide +kernel
example : sum? 1 0 [-1] = some (.top 1) := by decide +kernel
example : sum? 1 0 [1] = none := by decide +kernel

-- Little-endian nibbles. A carry or borrow can cross every low limb.
example : sum? 4 2 [255, 1] = some (.cons 0 (.cons 0 (.top 1))) := by decide +kernel
example : sum? 4 2 [0, -1] = some (.cons 15 (.cons 15 (.top 15))) := by decide +kernel
example : sum? 4 2 [-257, 257] = some (zero 4 2) := by decide +kernel
example : (sum? 4 2 [-256, 255]).map negative = some true := by decide +kernel
example : (sum? 4 2 [-1, 1]).map negative = some false := by decide +kernel

-- Endpoints, adjacent overflows and an out-of-range coefficient that cancels in place.
example : sum? 4 2 [-2048] = some (.cons 0 (.cons 0 (.top 8))) := by decide +kernel
example : sum? 4 2 [2047] = some (.cons 15 (.cons 15 (.top 7))) := by decide +kernel
example : sum? 4 2 [-2048, -1] = none := by decide +kernel
example : sum? 4 2 [2047, 1] = none := by decide +kernel
example : (sum? 4 2 [-2048, 4095]).map value = some 2047 := by decide +kernel

-- Low-word carry makes the remaining term +8. The signed top -1 brings it back in range.
example : sum? 4 1 [-1, 127] = some (.cons 14 (.top 7)) := by decide +kernel

private def pair (x y : Int) : Tree := .join (.block [x]) (.block [y])

-- The second low-limb temporary is 15 + 15 + 1. Signed high-word carries
-- can also cancel what would have been negative overflow without the carry.
example : ((pair 255 255).reduce? 4 2).map value = some 510 := by decide +kernel
example : ((pair (-1793) (-255)).reduce? 4 2).map value = some (-2048) := by decide +kernel
example : (pair 2047 1).reduce? 4 2 = none := by decide +kernel
example : (pair (-2048) (-1)).reduce? 4 2 = none := by decide +kernel

-- Final fit alone does not protect intermediate blocks, prefixes or joins.
example : sum? 4 2 [2047, 1, -1] = none := by decide +kernel
example : (sum? 4 2 [2047, -1, 1]).map value = some 2047 := by decide +kernel
example : (Tree.join (pair 2047 1) (.block [-1])).reduce? 4 2 = none := by decide +kernel
example : ((Tree.join (.block [2047]) (pair 1 (-1))).reduce? 4 2).map value =
    some 2047 := by decide +kernel

-- Maximum finite magnitudes measured in minimum subnormal units.
private def max32 : Int := (2 ^ 24 - 1) * 2 ^ 253
private def max64 : Int := (2 ^ 53 - 1) * 2 ^ 2045

example : max32.natAbs < 2 ^ 277 ∧ max64.natAbs < 2 ^ 2098 ∧
    (max64 * max64).natAbs < 2 ^ 4196 := by decide +kernel

example : (sum? 32 9 [max32, 1, -max32]).map value = some 1 := by decide +kernel
example : (sum? 32 66 [max64, 1, -max64]).map value = some 1 := by decide +kernel

example : ((Tree.join (.block [max64, max64, -1]) (.block [-max64, -max64])).reduce? 32 66).map
    value = some (-1) := by decide +kernel

example : (sum? 32 132 [max64 * max64, 1, -(max64 * max64)]).map value = some 1 := by
  decide +kernel

-- Reach both signed endpoints at full width and reject their immediate neighbors.
example : (sum? 32 66 [-(2 ^ 2143), 2 ^ 2143 - 1]).map value = some (-1) := by decide +kernel
example : sum? 32 66 [2 ^ 2143 - 1, 1] = none := by decide +kernel
example : sum? 32 66 [-(2 ^ 2143), -1] = none := by decide +kernel

-- The count and magnitude hypotheses apply only to the input multiset.
example (a b : Tree) (hp : a.terms.Perm b.terms) (hk : a.terms.length ≤ 2 ^ 45)
    (hm : ∀ x ∈ a.terms, x.natAbs < 2 ^ 2098) :
    a.reduce? 32 66 = b.reduce? 32 66 ∧ (b.reduce? 32 66).map value = some a.terms.sum := by
  have h := binary64_budget hk hm
  have he := reduce_perm (by decide) hp h
  exact ⟨he, he ▸ reduce_exact (by decide) a h⟩

end Silmaril.Numeric.Superaccumulator.Chunked
