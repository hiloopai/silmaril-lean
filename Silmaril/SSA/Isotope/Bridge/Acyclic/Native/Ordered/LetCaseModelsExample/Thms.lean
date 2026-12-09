module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.Native.Ordered.LetCaseModels.Thms
public import Silmaril.SSA.Isotope.Bridge.Acyclic.Native.Ordered.InstitutionExample.Thms

/-! # Regression: two equal-payload exits in LetCase arrow algebras

At the signature and sentences of `InstitutionExample` (`twoExit` and
`swapExit` at two exits of payload type `()`, the reindexing `raise`):

- **`live_arrow`**: in the arrow algebra of every admissible posetal model,
  the packed LetCase sentence of `twoExit lo ⊑ twoExit hi` holds;
- `swap_exact`: the swapped sentence holds natively exactly when its packed
  LetCase sentence holds in the arrow algebra (its derivability is rejected
  by `swap_not_entails`);
- **`raise_arrow`**: the arrow algebra of the reduct along `raise` is the
  LetCase reduct of the arrow algebra; **`raise_packed`**: the packed sentence
  of the relabelled sentence holds exactly when the packed sentence holds in
  the reduct;
- `no_packed_corridor_sig`: no corridor into the unrestricted LetCase
  refinement room has the packed sentence map, at a `J` with shared tensor
  comparisons.
-/

public section

namespace Silmaril.Isotope.Institution.Acyclic.Native.Ordered.Example

open CategoryTheory CategoryTheory.Limits
open scoped MonoidalCategory
open Silmaril.Logic.Metatheory.TheoryModel
open LetCase.Structural.Finite.Stop.PureAtom.PreGenExample (Lv N)
open LambdaSSA.Acyclic.Native.MultiExitExample (twoExit_native)

variable {V C : Type 1} [Category.{0} V] [Category.{0} C]
  [CartesianMonoidalCategory V] [SymmetricCategory V]
  [PremonoidalCategory C] [SymmetricPremonoidalCategory C]
  [HasFiniteCoproducts V] [HasFiniteCoproducts C]
  [DistributiveTensor V] [DistributivePremonoidalCategory C]
  [Iteration C] [ElgotCategory C] {J : V ⥤ C} [StrongElgotFreydCategory J]

theorem raise_arrow (M : PosetalModel J sig) :
    (M.reduct raise).arrowAlgebra = (OrderedAlgebra.reduct (casePres.map raise)).obj M.arrowAlgebra :=
  PosetalModel.arrowAlgebra_reduct raise M

variable [FreydCategory.CentralUnit J]

/-- **The live-exit refinement holds in every admissible arrow algebra.** -/
theorem live_arrow (M : PosetalModel J sig) (hM : Admissible M.model) :
    Refinement.Pair.Holds M.arrowAlgebra (packedPair (liveSentence .lo .hi)) :=
  exitLe_holds_arrow M hM (liveSentence .lo .hi) (twoExit_native rfl)

theorem swap_exact (M : PosetalModel J sig) (l l' : Lv) :
    RegionLe J M.model (nativeSentence (swapSentence l l')) ↔
      Refinement.Pair.Holds M.arrowAlgebra (packedPair (swapSentence l l')) :=
  M.exit_holds_iff (swapSentence l l')

/-- **Naturality along `raise`, at the actual sentence.** -/
theorem raise_packed (M : PosetalModel J sig) (l l' : Lv) :
    Refinement.Pair.Holds M.arrowAlgebra (packedPair (mapExit raise (liveSentence l l'))) ↔
      Refinement.Pair.Holds (M.reduct raise).arrowAlgebra (packedPair (liveSentence l l')) :=
  packedPair_relabel_holds raise M (liveSentence l l')

theorem no_packed_corridor_sig
    (shared : ∀ E X : V, ∃ h : J.obj E ⊗ J.obj X = J.obj (E ⊗ X),
      Functor.StrongPremonoidal.tensorIso (J := J) E X = eqToIso h)
    (c : orderedExitRoom J sig ⟶ Refinement.room (casePres.obj sig))
    (hc : ∀ e, c.sen e = [packedPair e]) : False :=
  no_packed_corridor_into_letCase shared N c hc

end Silmaril.Isotope.Institution.Acyclic.Native.Ordered.Example
