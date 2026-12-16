module

public import Silmaril.SSA.LocalPoolUniformity.Ledger.Defs
import Silmaril.Proofs.SSA.LocalPoolUniformity.Ledger

/-! The prefix test defines an equivariant, downward closed state space. -/

public section

namespace SSA.LocalPoolUniformity

open Nom SepAlg Pool.PoolTraces.Uniformity
open scoped ProdAlg

theorem regFull {i : ℕ} {x y : Reg} (h : OJoin (some ⟨i⟩) x y) :
    x = none ∧ y = some ⟨i⟩ :=
  Proofs.regFull h

theorem admissibleDown {a b w : Store} (h : Join a b w) (hw : Admissible w) : Admissible a :=
  Proofs.admissibleDown h hw

theorem admissibleSmul (π : FinPerm ℤ) {w : Store} (hw : Admissible w) : Admissible (π • w) :=
  Proofs.admissibleSmul π hw

end SSA.LocalPoolUniformity
