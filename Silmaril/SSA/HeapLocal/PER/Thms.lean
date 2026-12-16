module

public import Silmaril.SSA.HeapLocal.PER.Defs

import Silmaril.Proofs.SSA.HeapLocal.PER

public section

namespace Silmaril.SSA.HeapLocal.PER

open _root_.SSA _root_.SSA.SepAlg
variable {A : Type} [DecidableEq A]

/-- The two comparisons may use opposite splits of the same one-cell heap. -/
theorem counterexample (l : A) :
    let R := convolution partition trivialRel (Heap.single l (.num 0))
    R (0, ()) (1, ()) ∧ R (1, ()) (2, ()) ∧ ¬ R (0, ()) (2, ()) :=
  Proofs.counterexample l

end Silmaril.SSA.HeapLocal.PER
