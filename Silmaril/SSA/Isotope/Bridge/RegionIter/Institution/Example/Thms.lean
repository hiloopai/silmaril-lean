module

public import Silmaril.SSA.Isotope.Bridge.RegionIter.Institution.Example.Defs
public import Silmaril.SSA.Isotope.Bridge.RegionIter.Institution.Thms
public import Silmaril.SSA.Isotope.LetIter.Categorical.Soundness.Thms
import Silmaril.Proofs.SSA.Isotope.Bridge.RegionIter.Institution.Example

/-! # Regression: a nested cross-level equation through the comorphism

`nested_sat`: let `J` have shared tensor comparisons (so its transported
diagonals are central). Then in every LetIter-coherent model `K` with pure
primitive interpretations, the native region sentence `nestedEquation P`
holds in the reduct of `K` along `encodeComorphism`.

The proof uses the public corridor `encodeCorridor` only. Its satisfaction
condition reduces the native sentence to the compiled LetIter equation,
which holds by native LetIter soundness (`denote_equiv_of_coherent_shared_tensor`)
applied to the certificate `Example.nested_cert` (#7745).
-/

public section

namespace Silmaril.Isotope.Institution.Acyclic.Native.Example

open CategoryTheory CategoryTheory.Limits
open scoped MonoidalCategory

variable {α ε : Type} {V C : Type 1} [Category.{0} V] [Category.{0} C]
  [CartesianMonoidalCategory V] [SymmetricCategory V]
  [PremonoidalCategory C] [SymmetricPremonoidalCategory C]
  [HasFiniteCoproducts V] [HasFiniteCoproducts C]
  [DistributiveTensor V] [DistributivePremonoidalCategory C]
  [Iteration C] [ElgotCategory C] {J : V ⥤ C} [StrongElgotFreydCategory J]
  [FreydCategory.CentralUnit J]

omit [FreydCategory.CentralUnit J] in
/-- Shared tensor comparisons make every transported diagonal central. -/
theorem centralOfShared (shared : ∀ R S : V, ∃ e : J.obj R ⊗ J.obj S = J.obj (R ⊗ S),
      Functor.StrongPremonoidal.tensorIso (J := J) R S = eqToIso e) (X : V) :
    PremonoidalCategory.IsCentral (J.map (LetIter.ProofRelevant.Semantics.Categorical.duplicate X) ≫
      (Functor.StrongPremonoidal.tensorIso (J := J) X X).inv) :=
  centralOfShared_proof shared X

theorem nested_sat (shared : ∀ R S : V, ∃ e : J.obj R ⊗ J.obj S = J.obj (R ⊗ S),
      Functor.StrongPremonoidal.tensorIso (J := J) R S = eqToIso e)
    (P : InstrSig (Ty α) ε) (pe : ε) (K : IterModel J P)
    (pure : ∀ f : P.Instr, IsPure pe f → ∃ p : K.val.types.obj (instrSrc f) ⟶ K.val.types.obj (instrTrg f),
      (letI := K.val.instructions;
        LetIter.Semantics.Categorical.InstructionModel.denote (J := J) (M := K.val.types) f) = J.map p) :
    (regionRoom J P).Sat
      ((encodeCorridor (centralOfShared shared) P).mod.obj (ShrinkHoms.toShrinkHoms (Discrete.mk K)))
      (nestedEquation P) :=
  nested_sat_proof shared P pe K pure

end Silmaril.Isotope.Institution.Acyclic.Native.Example
