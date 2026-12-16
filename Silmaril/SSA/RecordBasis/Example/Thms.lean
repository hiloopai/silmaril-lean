module

public import Silmaril.SSA.RecordBasis.Example.Defs
import Silmaril.Proofs.SSA.RecordBasis.Example

/-! # A branch conflict on two cells in Krishnaswami's standard heap -/

public section

namespace SSA.RecordBasis.Example

open Ref SSA.Std HeapTypicality

theorem cells_reduced {m n : ℕ} (ne : m ≠ n) : Reduced (cell m) (cell n) :=
  Proofs.cells_reduced ne

/-- No common branch selector even with saturated outputs and arbitrary code. -/
theorem no_selector {h : RTm (model ℕ) [] (.prod (.arr Loc) (.arr Loc)) (.lab (.arr Loc))}
    {μ : Mode} {φ ψ θ : Fx}
    (typed : Der (specs ℕ) (effects ℕ)
      (.lab μ (.prod (.arr Loc ((cell 0).star .top) φ) (.arr Loc ((cell 1).star .top) ψ))
        h (.arr Loc ((cell 0).or (cell 1)) θ))) :
    ¬ EqAt (.arr Loc ((cell 0).or (cell 1)) .none)
      (.slet (.pair .stoup .stoup) h) .stoup ((cell 0).or (cell 1)) :=
  no_derived_dispatch (cells_reduced Nat.zero_ne_one) (δ := ((), 0))
    ⟨Heap.single 1 (.num 0), .inl ⟨1, rfl⟩⟩ typed

/-- Failure of this strategy does not refute meet. At the very same
union a projection from a duplicated stoup is equal to the stoup. -/
example : EqAt (.arr Loc ((cell 0).or (cell 1)) .none)
    (.fst (.pair .stoup .stoup)) .stoup ((cell 0).or (cell 1)) :=
  .andBeta1 (.fst (.pair .stoup .stoup)) .stoup

end SSA.RecordBasis.Example
