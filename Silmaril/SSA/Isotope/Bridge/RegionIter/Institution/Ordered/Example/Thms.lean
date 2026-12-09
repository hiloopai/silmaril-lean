module

public import Silmaril.SSA.Isotope.Bridge.RegionIter.Institution.Ordered.Example.Defs
public import Silmaril.SSA.Isotope.Bridge.RegionIter.Institution.Ordered.Thms
import Silmaril.Proofs.SSA.Isotope.Bridge.RegionIter.Institution.Ordered.Example

/-! # Regression: a strict refinement through the ordered institutions

The coin model `coinIterModel` carries inclusion of result sets on Kleisli
`SetM` homs and its `Ordered.Laws`. Through the public rooms and the compiler
corridor `encodeCorridor`:

- `exitInlFlip_regionSat`: its region reduct satisfies the native inequality
  `br 0 (inl ()) ⊑ br 0 (flip ())`. This is #7862's `exitInl_le_exitFlip`,
  derived from a LetIter `Refinement` by `denoteRegion_le_of_refinement`.
- `exitInlFlip_iterSat`: the model satisfies the compiled LetIter
  inequality, obtained from the corridor's satisfaction condition.
- `not_exitFlipInl_regionSat`, `not_exitFlipInl_iterSat`: the converse
  inequality fails natively and after compilation.
-/

public section

namespace Silmaril.Isotope.Institution.Acyclic.Native.Ordered.Example

open CategoryTheory
open LetIter.Semantics.Categorical.Ordered.SetModel

/-- Kleisli `SetM` has central transported diagonals. -/
theorem centralJS (X : Type) : PremonoidalCategory.IsCentral
    (JS.map (LetIter.ProofRelevant.Semantics.Categorical.duplicate X) ≫
      (Functor.StrongPremonoidal.tensorIso (J := JS) X X).inv) :=
  centralJS_proof X

/-- The coin model as an object of the ordered compiled-LetIter room. -/
noncomputable abbrev coinIterObj : (orderedIterRoom JS coinSig).Mod :=
  ShrinkHoms.toShrinkHoms (Discrete.mk coinIterModel)

theorem exitInlFlip_regionSat :
    (orderedRegionRoom JS coinSig).Sat ((encodeCorridor centralJS coinSig).mod.obj coinIterObj) exitInlFlip :=
  exitInlFlip_regionSat_proof

theorem not_exitFlipInl_regionSat :
    ¬ (orderedRegionRoom JS coinSig).Sat ((encodeCorridor centralJS coinSig).mod.obj coinIterObj) exitFlipInl :=
  not_exitFlipInl_regionSat_proof

theorem exitInlFlip_iterSat :
    (orderedIterRoom JS coinSig).Sat coinIterObj ((encodeCorridor centralJS coinSig).sen exitInlFlip) :=
  ((encodeCorridor centralJS coinSig).sat coinIterObj exitInlFlip).2 exitInlFlip_regionSat

theorem not_exitFlipInl_iterSat :
    ¬ (orderedIterRoom JS coinSig).Sat coinIterObj ((encodeCorridor centralJS coinSig).sen exitFlipInl) :=
  fun h => not_exitFlipInl_regionSat (((encodeCorridor centralJS coinSig).sat coinIterObj exitFlipInl).1 h)

end Silmaril.Isotope.Institution.Acyclic.Native.Ordered.Example
