module

public import Silmaril.SSA.Isotope.Bridge.RegionIter.Institution.Example.Defs
public import Silmaril.SSA.Isotope.Bridge.RegionIter.Institution.Thms
public import Silmaril.SSA.Isotope.LetIter.Categorical.Soundness.Thms
public import Silmaril.SSA.Isotope.LetIter.Categorical.Context.Thms

/-! # Proofs: the nested regression through the comorphism -/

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

/-- Shared tensor comparisons make every transported diagonal central. -/
theorem centralOfShared_proof (shared : ∀ R S : V, ∃ e : J.obj R ⊗ J.obj S = J.obj (R ⊗ S),
      Functor.StrongPremonoidal.tensorIso (J := J) R S = eqToIso e) (X : V) :
    PremonoidalCategory.IsCentral (J.map (LetIter.ProofRelevant.Semantics.Categorical.duplicate X) ≫
      (Functor.StrongPremonoidal.tensorIso (J := J) X X).inv) := by
  obtain ⟨e, he⟩ := shared X X
  exact LetIter.Semantics.Categorical.duplicate_central_of_tensor_eqToIso J _ e he

theorem nested_sat_proof [FreydCategory.CentralUnit J]
    (shared : ∀ R S : V, ∃ e : J.obj R ⊗ J.obj S = J.obj (R ⊗ S),
      Functor.StrongPremonoidal.tensorIso (J := J) R S = eqToIso e)
    (P : InstrSig (Ty α) ε) (pe : ε) (K : IterModel J P)
    (pure : ∀ f : P.Instr, IsPure pe f → ∃ p : K.val.types.obj (instrSrc f) ⟶ K.val.types.obj (instrTrg f),
      (letI := K.val.instructions;
        LetIter.Semantics.Categorical.InstructionModel.denote (J := J) (M := K.val.types) f) = J.map p) :
    (regionRoom J P).Sat
      ((encodeCorridor (centralOfShared_proof shared) P).mod.obj (ShrinkHoms.toShrinkHoms (Discrete.mk K)))
      (nestedEquation P) := by
  refine ((encodeCorridor (centralOfShared_proof shared) P).sat (ShrinkHoms.toShrinkHoms (Discrete.mk K))
    (nestedEquation P)).1 ?_
  intro da db
  let _ := K.val.instructions
  have cert := (Morphism.SSAIter.Example.nested_cert (α := α) (Φ := P.Instr) pe).trans
    (LetIter.LocallyNameless.Equiv.refl (Morphism.SSAIter.encodeRegion_hasType
      (Morphism.SSAIter.Example.direct_scoped (Φ := P.Instr))
      (Morphism.SSAIter.Example.direct_typed (α := α) (Φ := P.Instr))))
  exact LetIter.Semantics.Categorical.denote_equiv_of_coherent_shared_tensor J K.val.types K.2 shared pure
    cert da db

end Silmaril.Isotope.Institution.Acyclic.Native.Example
