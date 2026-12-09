module

public import Silmaril.SSA.Isotope.Bridge.RegionIter.Institution.Ordered.Defs
public import Silmaril.SSA.Isotope.Bridge.RegionIter.Order.SetModel.Thms
public import Silmaril.SSA.Isotope.LambdaSSA.Categorical.Coherence.FreeCodes.Thms

/-! # The powerset coin model as an ordered refinement-institution model

- `coinSig`: the coin signature (`flip : unit → unit + unit`) as a primitive
  signature over free type codes with Boolean effects.
- `coinOrder`: inclusion of result sets on Kleisli `SetM` homs, with its
  `Ordered.Laws` (`SetModel.setLaws`).
- `coinIterModel`: the coin interpretation as an ordered LetIter-coherent
  model carrying `coinOrder`.
- `exitInlFlip`: the native inequality `br 0 (inl ()) ⊑ br 0 (flip ())`;
  `exitFlipInl` is its converse.
-/

@[expose] public section

namespace Silmaril.Isotope.Institution.Acyclic.Native.Ordered.Example

open CategoryTheory
open LetIter.Semantics.Categorical.Ordered.SetModel
open Morphism.SSAIter.SetModel

/-- The coin signature. -/
abbrev coinSig : InstrSig (Ty Empty) Bool := InstrSig.mk Coin

/-- Inclusion of result sets, with its ordered laws. -/
noncomputable def coinOrder : HomOrder KS := ⟨setHomPreorder, setLaws⟩

/-- The coin interpretation in Kleisli `SetM`, ordered by inclusion. -/
noncomputable def coinIterModel : OrderedIterModel JS coinSig :=
  ⟨⟨⟨MS, coinInstructions, LambdaSSA.Semantics.Categorical.RegionTypingCoherent.freeCodes (Φ := Coin) JS MS⟩,
    coinCoherent⟩, coinOrder⟩

/-- The native inequality `br 0 (inl ()) ⊑ br 0 (flip ())`. -/
def exitInlFlip : RegionInequality coinSig :=
  ⟨⟨0, .nil, 1, exits⟩, ⟨exitInl, exitInl_typed⟩, ⟨exitFlip, exitFlip_typed⟩⟩

/-- The converse inequality `br 0 (flip ()) ⊑ br 0 (inl ())`. -/
def exitFlipInl : RegionInequality coinSig :=
  ⟨⟨0, .nil, 1, exits⟩, ⟨exitFlip, exitFlip_typed⟩, ⟨exitInl, exitInl_typed⟩⟩

end Silmaril.Isotope.Institution.Acyclic.Native.Ordered.Example
