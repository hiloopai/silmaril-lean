module

public import Silmaril.SSA.Isotope.LetIter.Categorical.Empty.Validity.Defs
public import Silmaril.SSA.Isotope.LetIter.Categorical.Equations.Thms
public import Silmaril.SSA.Isotope.LetIter.Categorical.Syntactic.AbortSequence.Category.Model.LocallySmallValidity.Thms
import Silmaril.SSA.Isotope.LetIter.Categorical.Empty.Thms

/-! # Failure of categorical reflection for exact native LetIter -/

public section

namespace Silmaril.Isotope.LetIter.Semantics.Categorical.AbortCounterexample

open Silmaril.Isotope.LetIter.LocallyNameless (Equiv)
open Silmaril.Isotope.LetIter.LocallyNameless.Intrinsic.CategoricalEquations
  (ofTerm complete valid_iff_repairedLocallySmallValidity)
open Syntactic (RepairedLocallySmallValidity abortEquiv_iff_repairedLocallySmallValidity)

local instance : HasTy Bool (Ty Empty) := signature.hasTy
local instance : HasEff Bool Bool := signature.hasEff
local instance : EffectIteration Bool := EffectIteration.complete Bool

/-- With purity test `false`, the two closed Unit endpoints at effect bound
`true` agree in every locally small coherent shared-tensor, central-unit strong
Elgot Freyd model respecting primitive purity. Exact native equivalence still
distinguishes them. Both Boolean instructions in the signature are effectful. -/
theorem directAbort_valid_and_not_equiv :
    RepairedLocallySmallValidity false directAbortDerivation sequencedAbortDerivation ∧
      ¬ Equiv false (Ctx.nil : Ctx Empty (Ty Empty)) .nil directAbort.val sequencedAbort.val Ty.unit :=
  ⟨(abortEquiv_iff_repairedLocallySmallValidity false directAbortDerivation sequencedAbortDerivation).mp
      (.sequence (.op .unit)), exact_abortSequence_unprovable⟩

/-- The categorical equation API equates the direct and sequenced abort
at Boolean top effect and purity test `false`. -/
theorem directAbort_ofTerm_eq_sequencedAbort : ofTerm false directAbort = ofTerm false sequencedAbort :=
  complete false ((valid_iff_repairedLocallySmallValidity false (a := directAbort) (b := sequencedAbort)
    directAbortDerivation sequencedAbortDerivation).mpr directAbort_valid_and_not_equiv.1)

end Silmaril.Isotope.LetIter.Semantics.Categorical.AbortCounterexample
