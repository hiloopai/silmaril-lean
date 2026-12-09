module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.Native.Ordered.Reflection.Thms
public import Silmaril.SSA.Isotope.Bridge.Acyclic.Native.Ordered.InstitutionExample.Thms

/-! # Regression: reflected arrow algebras of arbitrary ordered models

At the two equal-payload exits of `InstitutionExample`, for **every** ordered
region model (no antisymmetry assumed):

- **`live_reflected`**: in every admissible model, the packed live-exit
  refinement holds in the reflected arrow algebra;
- `swap_reflected`: the swapped sentence holds natively exactly when its
  packed LetCase sentence holds in the reflected arrow algebra;
- **`swap_indiscrete`**: the indiscrete re-ordering of any model (all arrows
  mutually `≤`, so not posetal once a hom-set has two arrows) satisfies the
  swapped packed sentence in its reflected algebra, hence natively;
- `raise_reflected` / `raise_reflected_comorphism`: naturality of the reflected
  algebra and of the bundled comorphism along `raise`;
- `reflected_realized_compat`: through posetal models, the reflected
  written-exit corridor is the posetal one.
-/

public section

namespace Silmaril.Isotope.Institution.Acyclic.Native.Ordered.Example

open CategoryTheory CategoryTheory.Limits
open LetCase.Structural.Finite.Stop.PureAtom.PreGenExample (Lv N)
open LetCase.Structural.Finite.Stop.PureAtom.PreTest (TEff)
open LambdaSSA.Acyclic.Native.MultiExitExample (twoExit_native)

variable {V C : Type 1} [Category.{0} V] [Category.{0} C]
  [CartesianMonoidalCategory V] [SymmetricCategory V]
  [PremonoidalCategory C] [SymmetricPremonoidalCategory C]
  [HasFiniteCoproducts V] [HasFiniteCoproducts C]
  [DistributiveTensor V] [DistributivePremonoidalCategory C]
  [Iteration C] [ElgotCategory C] {J : V ⥤ C} [StrongElgotFreydCategory J]

theorem raise_reflected (K : OrderedRegionModel J sig) :
    (K.reduct raise).reflectedAlgebra =
      (Logic.Metatheory.TheoryModel.OrderedAlgebra.reduct (casePres.map raise)).obj K.reflectedAlgebra :=
  OrderedRegionModel.reflectedAlgebra_reduct raise K

variable [FreydCategory.CentralUnit J]

/-- **The live-exit refinement holds in the reflected algebra of every admissible model.** -/
theorem live_reflected (K : OrderedRegionModel J sig) (hK : Admissible K) :
    Refinement.Pair.Holds K.reflectedAlgebra (packedPair (liveSentence .lo .hi)) :=
  (exit_holds_reflected K _).mp (regionLe_of_exitLe K hK (liveSentence .lo .hi) (twoExit_native rfl))

theorem swap_reflected (K : OrderedRegionModel J sig) (l l' : Lv) :
    RegionLe J K (nativeSentence (swapSentence l l')) ↔
      Refinement.Pair.Holds K.reflectedAlgebra (packedPair (swapSentence l l')) :=
  exit_holds_reflected K (swapSentence l l')

/-- **A non-posetal re-ordering**: the indiscrete model satisfies the swapped
packed sentence in its reflected algebra, and hence natively. -/
theorem swap_indiscrete (K : OrderedRegionModel J sig) (l l' : Lv) :
    Refinement.Pair.Holds K.indiscrete.reflectedAlgebra (packedPair (swapSentence l l')) ∧
      RegionLe J K.indiscrete (nativeSentence (swapSentence l l')) :=
  ⟨indiscrete_holds K _, (exit_holds_reflected K.indiscrete _).mpr (indiscrete_holds K _)⟩

/-- The bundled comorphism's naturality law at `raise`. -/
theorem raise_reflected_comorphism :
    exitCorridor (J := J) raise ≫ exitReflectedCorridor sig =
      exitReflectedCorridor sig ≫ reflectedCorridor raise :=
  (exitReflectedComorphism (J := J) (Ty Unit) TEff).ρ.naturality raise

theorem reflected_realized_compat :
    exitReflectedCorridor (J := J) sig ≫ reflectedRealizedCorridor sig = exitRealizedCorridor sig :=
  exitReflected_realized sig

end Silmaril.Isotope.Institution.Acyclic.Native.Ordered.Example
