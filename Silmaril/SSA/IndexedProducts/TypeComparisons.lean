module

public import Silmaril.SSA.IndexedProducts.TypeChoices
import Silmaril.Proofs.SSA.IndexedProducts.TypeChoices

/-! # The categorical comparisons compute to the executable encodings -/

@[expose] public section

namespace Silmaril.SSA.IndexedProducts.Categorical

open CategoryTheory Limits

universe u
variable {n : Nat} (A : Fin n → Type u)

theorem proj_pack (i : Fin n) (x : Tuple A) :
    proj PUnit Types.binaryProductCone A i (prodEquiv A x) = x i :=
  Silmaril.Proofs.SSA.IndexedProducts.proj_pack A i x

theorem inj_eq (i : Fin n) (x : A i) :
    inj PEmpty Types.binaryCoproductCocone A i x = sumEquiv A ⟨i, x⟩ :=
  Silmaril.Proofs.SSA.IndexedProducts.inj_eq A i x

/-- Equality of isomorphisms also determines both decoders. -/
theorem productComparison_types :
    (productComparison typeIndexed.products typeBinary.finite.products).app A =
      (prodEquiv A).toIso := by
  refine Iso.ext (Fan.IsLimit.hom_ext (typeBinary.finite.products A).isLimit _ _ fun i => ?_)
  refine (comparison_proj typeIndexed.products typeBinary.finite.products A i).trans ?_
  ext x
  exact (proj_pack A i x).symm

theorem coproductComparison_types :
    (coproductComparison typeIndexed.coproducts typeBinary.finite.coproducts).app A =
      (sumEquiv A).toIso := by
  refine Iso.ext (Cofan.IsColimit.hom_ext (typeIndexed.coproducts A).isColimit _ _ fun i => ?_)
  refine (inj_comparison typeIndexed.coproducts typeBinary.finite.coproducts A i).trans ?_
  ext x
  exact inj_eq A i x

end Silmaril.SSA.IndexedProducts.Categorical
