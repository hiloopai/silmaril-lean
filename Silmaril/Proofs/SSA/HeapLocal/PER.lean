module

public import Silmaril.SSA.HeapLocal.PER.Defs

public section

namespace Silmaril.SSA.HeapLocal.PER.Proofs

open _root_.SSA _root_.SSA.SepAlg
variable {A : Type} [DecidableEq A]

/-- The two comparisons may use opposite splits of the same one-cell heap. -/
theorem counterexample (l : A) :
    let R := convolution partition trivialRel (Heap.single l (.num 0))
    R (0, ()) (1, ()) ∧ R (1, ()) (2, ()) ∧ ¬ R (0, ()) (2, ()) := by
  let w := Heap.single l (.num 0)
  refine ⟨⟨Heap.empty, w, ?_, rfl, join_comm (join_emp _)⟩,
    ⟨w, Heap.empty, ?_, rfl, join_emp _⟩, ?_⟩
  · simp [partition, Heap.empty]
  · simp [partition, w]
  · rintro ⟨h, _, e, _⟩
    simp [partition] at e

end Silmaril.SSA.HeapLocal.PER.Proofs
