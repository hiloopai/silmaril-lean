module

import Silmaril.Numeric.Superaccumulator.Binned.Thms

/-! Kernel checks for count retention, cancellation, sparse storage and signed width. -/

namespace Silmaril.Numeric.Superaccumulator.Binned

private def left := reduce [⟨12, 7⟩, ⟨0, -3⟩]
private def right := reduce [⟨12, -7⟩, ⟨2, 1⟩, ⟨0, -1⟩]

example : (merge left right).toList = [(0, ⟨2, -4⟩), (2, ⟨1, 1⟩), (12, ⟨2, 0⟩)] := by
  decide +kernel
example : grid (merge left right) = 0 := by decide +kernel
example : (reduce [⟨1000000000, 1⟩, ⟨0, 0⟩]).size = 2 := by decide +kernel

-- Four maximal negative three-bit magnitudes fit six signed bits. Five bits wrap.
private def four := reduce (List.replicate 4 ⟨9, -7⟩)
example : four[9]? = some ⟨4, -28⟩ := by decide +kernel
example : (BitVec.ofInt 6 (-28)).toInt = -28 ∧ (BitVec.ofInt 5 (-28)).toInt = 4 := by
  decide +kernel

end Silmaril.Numeric.Superaccumulator.Binned
