module

public import Silmaril.SSA.HeapLocal.Comparison.Defs

import Silmaril.Proofs.SSA.HeapLocal.Comparison

public section

namespace Silmaril.SSA.HeapLocal.Predicate

open _root_.SSA CategoryTheory
variable {W : Type} [SepAlg W] (X Y : Object W)

theorem leftOrder_eq (c : Prog W X) (d : Prog W Y) :
    leftOrder X Y (c, d) = forward c d :=
  Proofs.leftOrder_eq X Y c d

theorem rightOrder_eq (c : Prog W X) (d : Prog W Y) :
    rightOrder X Y (c, d) = backward c d :=
  Proofs.rightOrder_eq X Y c d

variable {A : Type} [DecidableEq A] [Infinite A]

/-- The tensor precondition holds even where the two strength composites differ. -/
theorem noncommutative (l : A) :
    Heap.empty ∈ (pairObj (T₁ (probeObj A)) (T₁ (allocObj A))).holds (probe l, allocate A) ∧
    leftOrder (probeObj A) (allocObj A) ≠ rightOrder (probeObj A) (allocObj A) :=
  Proofs.noncommutative l

end Silmaril.SSA.HeapLocal.Predicate
