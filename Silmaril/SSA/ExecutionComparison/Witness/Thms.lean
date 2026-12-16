module

public import Silmaril.SSA.ExecutionComparison.Witness.Defs
import Silmaril.Proofs.SSA.ExecutionComparison.Witness

/-! New execution lemmas for Neel Krishnaswami’s λ_lab. See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.ExecutionComparison.Witness

open Nom SepAlg Machine

/-- Reading a known cell and testing for zero agrees with a constant leaf in every frame. -/
theorem read_at (l n : ℕ) : M.Agree (read l) (Tree.ret (n == 0)) (cell l n) :=
  Proofs.read_at l n

/-- The corrected behavioral reading is read-only on the entire union. -/
theorem behavioral (l : ℕ) : M.Ro (read l) (⋃ n, cell l n) :=
  Proofs.behavioral l

/-- Theory §4.6. A single empty-word witness fails on disjunction. -/
theorem no_leaf (l : ℕ) : ¬ ∃ b, M.Agree (read l) (leaf b) (cell l 0 ∪ cell l 1) :=
  Proofs.no_leaf l

/-- The same obstruction applies to an existential over the stored number. -/
theorem no_existential_leaf (l : ℕ) : ¬ ∃ b, M.Agree (read l) (leaf b) (⋃ n, cell l n) :=
  Proofs.no_existential_leaf l

end SSA.ExecutionComparison.Witness
