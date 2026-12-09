module

public import Silmaril.SSA.Isotope.Bridge.RegionIter.Institution.Ordered.Example.Defs
public import Silmaril.SSA.Isotope.Bridge.RegionIter.Institution.Ordered.Thms

/-! # Proofs: the strict coin refinement in the ordered institutions -/

public section

namespace Silmaril.Isotope.Institution.Acyclic.Native.Ordered.Example

open CategoryTheory
open LetIter.Semantics.Categorical.Ordered.SetModel
open Morphism.SSAIter.SetModel

theorem centralJS_proof (X : Type) : PremonoidalCategory.IsCentral
    (JS.map (LetIter.ProofRelevant.Semantics.Categorical.duplicate X) ≫
      (Functor.StrongPremonoidal.tensorIso (J := JS) X X).inv) :=
  LetIter.Semantics.Categorical.duplicate_central_of_tensor_eqToIso JS _ rfl rfl

theorem exitInlFlip_regionSat_proof :
    (orderedRegionRoom JS coinSig).Sat
      ((encodeCorridor centralJS_proof coinSig).mod.obj (ShrinkHoms.toShrinkHoms (Discrete.mk coinIterModel)))
      exitInlFlip :=
  exitInl_le_exitFlip

theorem not_exitFlipInl_regionSat_proof :
    ¬ (orderedRegionRoom JS coinSig).Sat
      ((encodeCorridor centralJS_proof coinSig).mod.obj (ShrinkHoms.toShrinkHoms (Discrete.mk coinIterModel)))
      exitFlipInl :=
  not_exitFlip_le_exitInl

end Silmaril.Isotope.Institution.Acyclic.Native.Ordered.Example
