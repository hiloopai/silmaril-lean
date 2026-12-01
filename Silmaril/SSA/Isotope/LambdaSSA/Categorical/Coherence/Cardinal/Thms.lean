module

public import Silmaril.SSA.Isotope.LambdaSSA.Categorical.Coherence.Cardinal.Defs
import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Categorical.Cardinal

/-! # Exact typing coherence fails for the cardinal type formers

`RegionTypingCoherent.freeCodes` proves functionality of the exact denotation
graphs in every model over the free codes `Ty`. The same statement fails over
`Card`, whose product code `4` is both `2 × 2` and `1 × 4`.

The standard finite-set model of `Card` in the Kleisli category of `Part` has
every instance and the shared tensor comparison that `Valid` quantifies over.
The two typings of `swapTerm` and of `swapRegion` have exact witnesses with
different arrows. The obstruction is semantic: it is not only the absence of a
common typing.
-/

public section

namespace Silmaril.Isotope.LambdaSSA.Semantics.Categorical.Cardinal

open CategoryTheory CategoryTheory.Limits
open scoped MonoidalCategory
open Silmaril.Isotope.LetIter.Semantics.Categorical (TypeModel InstructionModel)

attribute [local instance] instructions

/-- The tensor comparison of the Kleisli inclusion is an identity. -/
theorem sharedTensor (E X : Type) :
    ∃ h : pureJ.obj E ⊗ pureJ.obj X = pureJ.obj (E ⊗ X),
      Functor.StrongPremonoidal.tensorIso (J := pureJ) E X = eqToIso h :=
  ⟨rfl, rfl⟩

/-- At the input `[4]` and result `4`, the two typings of `swapTerm` have
exact term witnesses with different arrows. -/
theorem swap_witnesses : ∃ f g, Denotes pureJ model swapTerm_typed_two_two f ∧
    Denotes pureJ model swapTerm_typed_two_two g ∧ f ≠ g :=
  Proofs.SSA.Isotope.LambdaSSA.Categorical.Cardinal.swap_witnesses

/-- The exact term graph of the standard cardinal model is not functional. -/
theorem not_typingCoherent : ¬ TypingCoherent (Φ := Empty) pureJ model :=
  Proofs.SSA.Isotope.LambdaSSA.Categorical.Cardinal.not_typingCoherent

/-- The exact region graph of the standard cardinal model is not functional at
the input `[4]` and the ordered exit list `[4]`. -/
theorem not_regionTypingCoherent : ¬ RegionTypingCoherent (Φ := Empty) pureJ model :=
  Proofs.SSA.Isotope.LambdaSSA.Categorical.Cardinal.not_regionTypingCoherent

/-- The free-code coherence theorem does not extend to arbitrary type formers.
For the cardinal codes, a model in the exact universes and with every instance
and the shared tensor comparison of `Valid` is not region-typing coherent. -/
theorem not_forall_regionTypingCoherent :
    ¬ ∀ {V C : Type 1} [Category.{0} V] [Category.{0} C]
      [CartesianMonoidalCategory V] [SymmetricCategory V]
      [PremonoidalCategory C] [SymmetricPremonoidalCategory C]
      [HasFiniteCoproducts V] [HasFiniteCoproducts C]
      [DistributiveTensor V] [DistributivePremonoidalCategory C]
      [Iteration C] [ElgotCategory C] (J : V ⥤ C)
      [StrongElgotFreydCategory J] [FreydCategory.CentralUnit J]
      (M : TypeModel Card V) [InstructionModel J M Empty],
      (∀ E X : V, ∃ h : J.obj E ⊗ J.obj X = J.obj (E ⊗ X),
        Functor.StrongPremonoidal.tensorIso (J := J) E X = eqToIso h) →
      RegionTypingCoherent (Φ := Empty) J M :=
  fun h => not_regionTypingCoherent (h pureJ model sharedTensor)

end Silmaril.Isotope.LambdaSSA.Semantics.Categorical.Cardinal
