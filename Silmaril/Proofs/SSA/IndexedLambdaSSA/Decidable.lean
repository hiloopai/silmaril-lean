module

public import Silmaril.SSA.Isotope.LetIter.Defs

/-! Structural equality for the validator. Imported privately to avoid an orphan instance. -/

namespace Silmaril.Proofs.SSA.IndexedLambdaSSA

deriving instance DecidableEq for Silmaril.Isotope.LetIter.LocallyNameless.Tm

end Silmaril.Proofs.SSA.IndexedLambdaSSA
