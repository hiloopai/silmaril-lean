module

public import Silmaril.SSA.IndexedProducts.Endpoints
public import Mathlib.CategoryTheory.Limits.Types.Products
public import Mathlib.CategoryTheory.Limits.Types.Coproducts

/-! # The usual value types as choices of categorical (co)products -/

@[expose] public section

namespace Silmaril.SSA.IndexedProducts.Categorical

open CategoryTheory Limits

universe u

def typeBinary : BinaryChoices (Type u) where
  one := PUnit
  terminal := Types.isTerminalPUnit
  zero := PEmpty
  initial := IsInitial.ofUniqueHom (fun _ => ↾PEmpty.elim) (by intro _ _; ext x; cases x)
  products := Types.binaryProductLimitCone
  coproducts := Types.binaryCoproductColimitCocone

def typeIndexed : FiniteChoices (Type u) where
  products A := Types.productLimitCone A
  coproducts A := Types.coproductColimitCocone A

end Silmaril.SSA.IndexedProducts.Categorical
