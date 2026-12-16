module

import Silmaril.SSA.FreydAction.Thms
import Silmaril.SSA.Krishnaswami.Model.Rel.Thms

/-! # Public clients of the Freyd comparison -/

namespace SSA.FreydAction.Examples

open CategoryTheory Limits SequentialFoundations
open scoped MonoidalCategory

universe u v s w
variable {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V]
  [SymmetricCategory V]

/-- Krishnaswami's nondeterministic model, including all indexed case and
sequencing operations. No iterator is needed for this comparison. -/
theorem relations :
    (roundTrip (TypeModel.rel.{u}.toIndexedFreyd.toFreyd)).toIndexed =
      TypeModel.rel.{u}.toIndexedFreyd :=
  indexedRoundTrip _

/-- Canonical Kleisli tensors are central and the adjunction gives preservation. -/
theorem kleisli [Distributive V] (T : Monad V) [T.Strong] :
    ∃ F : Freyd.{v} V, Nonempty (Representation (Kleisli.Adjunction.toKleisli T) F) := by
  have : PreservesColimitsOfSize.{v, v} (Kleisli.Adjunction.toKleisli T) :=
    (Kleisli.Adjunction.adj T).leftAdjoint_preservesColimits
  exact (representable_iff _).2 ⟨kleisliCentralTensor T, inferInstance⟩

variable {C : Type s} [Category.{w} C]
  [PremonoidalCategory C] [SymmetricPremonoidalCategory C]
  [HasFiniteCoproducts V] [HasFiniteCoproducts C]
  [DistributiveTensor V] [DistributivePremonoidalCategory C]
  (J : V ⥤ C) [DistributiveFreydCategory J] [CentralTensor J]

attribute [local instance] nativeBase

theorem triangle : J ⋙ (nativeEquivalence J).inverse = includePure (ofNative J) :=
  (ofNativeRepresentation J).inverseOverBase_eq

theorem nativeBindCase {R A B D : V} (f : J.obj R ⟶ J.obj (A ⨿ B))
    (l : J.obj (R ⊗ A) ⟶ J.obj D) (r : J.obj (R ⊗ B) ⟶ J.obj D) :
    (ofNative J).toIndexed.bind f ((ofNative J).toIndexed.case l r) =
      Silmaril.Isotope.LetIter.ProofRelevant.Semantics.Categorical.caseWithContext J f l r :=
  bind_case_eq J f l r

end SSA.FreydAction.Examples
