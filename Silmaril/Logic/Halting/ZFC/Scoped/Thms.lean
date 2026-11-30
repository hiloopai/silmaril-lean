module

public import Silmaril.Logic.Halting.ZFC.Thms
import Silmaril.Logic.SetTheory.Thms

@[expose] public section

namespace Silmaril.Logic.Halting.ZFC

/-- The scoped ZFC calculus has the existing `ZFSet` consistency proof in Lean. For that same
calculus, conditional nonprovability of nonhalting therefore needs only the applicable Löb rule. -/
theorem scoped_not_provable_nonhalting (A : Arithmetization) (loeb : A.Loeb) :
    ¬ Provable A.nonhaltingSentence :=
  not_provable_nonhalting A loeb SetTheory.Theorems.zfc_consistent

/-- The corresponding scoped positive result still requires the standard interpretation of the
code formulas, which transfers soundness from the set model to the operational scan. -/
theorem scoped_not_provable_halting (coding : ProofCoding) (A : Arithmetization)
    (standard : StandardInterpretation coding A) : ¬ Provable A.haltingSentence :=
  not_provable_halting coding A standard SetTheory.Theorems.zfc_consistent

end Silmaril.Logic.Halting.ZFC
