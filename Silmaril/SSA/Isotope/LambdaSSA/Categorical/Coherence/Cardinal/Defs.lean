module

public import Silmaril.SSA.Isotope.LambdaSSA.Categorical.Defs
public import Silmaril.Semantics.Categories.Thms
public import Silmaril.Semantics.ElgotMonads.Thms
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.CategoryTheory.Limits.Types.Coproducts

/-! # Finite cardinalities as LambdaSSA type codes

`Card` reads a type code as a finite cardinality: products multiply, coproducts
add, and the unit and empty codes are `1` and `0`. The type formers are not
injective. For example the code `4` is both `2 × 2` and `1 × 4`.

The standard model sends `n` to `Fin n`, uses Mathlib's `finProdFinEquiv` and
`finSumFinEquiv` for the product and coproduct comparisons, and interprets
computations in the Kleisli category of `Part`. It uses `Valid`'s object and
hom universes. The signature `Empty` has no instructions.

`swapTerm` destructures the newest variable and returns its components in
reverse order. At the input `[4]` and result `4`, it has a typing derivation
through `4 = 2 × 2` and another through `4 = 1 × 4`.
-/

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA.Semantics.Categorical.Cardinal

open CategoryTheory CategoryTheory.Limits
open scoped MonoidalCategory
open Silmaril.Isotope.LetIter.Semantics.Categorical (TypeModel InstructionModel)

/-- A type code read as a finite cardinality. -/
structure Card : Type where
  /-- The number of values of the code. -/
  size : Nat

instance : TypeFormers Card where
  product A B := ⟨A.size * B.size⟩
  unit := ⟨1⟩
  coprod A B := ⟨A.size + B.size⟩
  empty := ⟨0⟩

/-- The empty signature: no instructions. -/
instance : HasTy Empty Card where
  src f := f.elim
  trg f := f.elim

/-- Computations: Kleisli arrows of the partiality monad. -/
abbrev Comp : Type 1 := Kleisli (Kleisli.Type.TM Part)

/-- Pure functions as partial computations. -/
abbrev pureJ : Type ⥤ Comp := Kleisli.Adjunction.toKleisli (Kleisli.Type.TM Part)

/-- The standard finite-set model of the cardinal type formers. -/
@[instance_reducible] noncomputable def model : TypeModel Card Type where
  obj A := Fin A.size
  productIso A B := (finProdFinEquiv (m := A.size) (n := B.size)).symm.toIso
  unitIso := (Equiv.ofUnique (Fin 1) PUnit).toIso
  coprodIso A B := (finSumFinEquiv (m := A.size) (n := B.size)).symm.toIso ≪≫
    (Types.binaryCoproductIso (Fin A.size) (Fin B.size)).symm
  emptyIsInitial := IsInitial.ofIso Types.isInitialPEmpty (Equiv.equivOfIsEmpty PEmpty (Fin 0)).toIso

/-- No instruction needs an interpretation. -/
@[instance_reducible] def instructions : InstructionModel pureJ model Empty where
  denote f := f.elim

/-- The cardinal code with `n` values. -/
abbrev code (n : Nat) : Card := ⟨n⟩

/-- Destructure the newest variable `(a, b)` and return `(b, a)`. -/
def swapTerm : Tm Empty := .let₂ (.var 0) (.pair (.var 0) (.var 1))

/-- The same swap returned through the only exit. -/
def swapRegion : Region Empty := .br 0 swapTerm

/-- Destructure `4` as `2 × 2`; the swapped pair has code `2 × 2 = 4`. -/
theorem swapTerm_typed_two_two : Tm.HasType [code 4] swapTerm (code 4) :=
  Tm.HasType.let₂ (A := code 2) (B := code 2) (.var rfl)
    (show Tm.HasType _ _ (Silmaril.product (code 2) (code 2)) from .pair (.var rfl) (.var rfl))

/-- Destructure `4` as `1 × 4`; the swapped pair has code `4 × 1 = 4`. -/
theorem swapTerm_typed_one_four : Tm.HasType [code 4] swapTerm (code 4) :=
  Tm.HasType.let₂ (A := code 1) (B := code 4) (.var rfl)
    (show Tm.HasType _ _ (Silmaril.product (code 4) (code 1)) from .pair (.var rfl) (.var rfl))

theorem swapRegion_typed : Region.HasType [code 4] swapRegion [code 4] :=
  .br rfl swapTerm_typed_two_two

end Silmaril.Isotope.LambdaSSA.Semantics.Categorical.Cardinal
