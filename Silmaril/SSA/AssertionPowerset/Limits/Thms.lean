module

public import Silmaril.SSA.AssertionPowerset.Limits.Defs
import Silmaril.Proofs.SSA.AssertionPowerset.Limits.Laws

@[expose] public section

namespace Silmaril.SSA.AssertionPowerset.Limits

open _root_.SSA

theorem valid (S : Set State) : (spec S).Valid :=
  Proofs.valid S

/-- (C4) Even reflexivity can fail the typing presupposition, despite I2. -/
theorem missing_contract :
    (spec ∅).Equivalent perform perform ⊤ ⊤ ∧
      ¬ (spec ∅).Proves (spec ∅).noSchemas true perform perform ⊤ ⊤ :=
  Proofs.missing_contract

/-- (S9) With trivial specifications and no extra equations, effectful simulation is stronger. -/
theorem sim_not_conservative :
    (spec Set.univ).Proves (spec Set.univ).noSchemas false spin (perform.ssubst spin) ⊤ ⊤ ∧
      ¬ LEqv spin (perform.ssubst spin) :=
  Proofs.sim_not_conservative

/-- With an oracle for fixed data, pure rewriting alone can identify distinct constants. -/
theorem rewrite_not_conservative :
    (spec Set.univ).Proves (spec Set.univ).noSchemas false (jump false) (jump true) ⊤ ⊤ ∧
      ¬ LEqv (jump false) (jump true) :=
  Proofs.rewrite_not_conservative

end Silmaril.SSA.AssertionPowerset.Limits
