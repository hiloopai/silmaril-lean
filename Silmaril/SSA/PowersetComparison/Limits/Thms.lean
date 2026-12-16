module

public import Silmaril.SSA.PowersetComparison.Limits.Defs

import Silmaril.Proofs.SSA.PowersetComparison.Limits

/-! A new test of C2 in Neel Krishnaswami's powerset note, §7.4. -/

public section

namespace Silmaril.SSA.PowersetComparison.Bit

open _root_.SSA SSA.SepAlg AssertionPowerset HeapTheory Silmaril.Relational.UB

theorem supply_infinite (b : Bool) : (supply b).Infinite :=
  Proofs.supply_infinite b

/-- Every frame still leaves at least one vacant location of each class.
Either program restores the whole heap and can return either bit. -/
theorem outcomes (n : Bool) (γ : data.spec.Env ctx) (w : data.State) :
    data.spec.run (code n) γ .unit w = Catastrophic.defined {p | p.2 = w} :=
  Proofs.outcomes n γ w

/-- Negative answer to C2 with the six schemas, all valid entailments
and even arbitrary intermediate loops. Extensionality proves this pair. -/
theorem counterexample :
    data.spec.Equivalent (code false) (code true) pre post ∧
    data.spec.Proves (Law data) true (code false) (code true) pre post ∧
    ¬ data.spec.Proves (Law data) false (code false) (code true) pre post :=
  Proofs.counterexample

end Silmaril.SSA.PowersetComparison.Bit
