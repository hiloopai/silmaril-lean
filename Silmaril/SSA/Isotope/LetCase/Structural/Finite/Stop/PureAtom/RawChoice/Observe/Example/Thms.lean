module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.RawChoice.Observe.Thms
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.RawChoice.Example.Thms
import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.RawChoice.Observe.Example

/-! # Typed finite histories of a two-call erased term

The erased `k1(k2(x))` under the raw choice primitive:
- `nest12_obs`: its histories are exactly the outcomes of the typed run
  `pending k2 x >>= pending k1`;
- `pending_first`: the first call pending, with the empty history;
- `pending_second`: after one typed reply `y`, the second call pending;
- `completed`: both replies, then the return.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.RawChoice.RawExample

open EffectExample (EOp)
open LambdaSSA.Semantics.Interaction (term)

theorem nest12_obs :
    obs (.base ()) (term (choicePrimitive (false : Bool) chE) env nest12) =
      (pending (α := Unit) EOp.k2 (Code.input 0 : Code EOp) >>= fun y => pending EOp.k1 y).outcomes :=
  nest12_obs_proof

theorem pending_first :
    ((.error ⟨EOp.k2, (Code.input 0 : Code EOp)⟩, 1) :
      Except (CCall Unit EOp) (CVal Unit EOp (.base ())) × FreeMonoid (CEvent Unit EOp)) ∈
      obs (.base ()) (term (choicePrimitive (false : Bool) chE) env nest12) :=
  pending_first_proof

theorem pending_second (y : CVal Unit EOp (.base ())) :
    ((.error ⟨EOp.k1, y⟩, FreeMonoid.of ⟨EOp.k2, (Code.input 0 : Code EOp), y⟩) :
      Except (CCall Unit EOp) (CVal Unit EOp (.base ())) × FreeMonoid (CEvent Unit EOp)) ∈
      obs (.base ()) (term (choicePrimitive (false : Bool) chE) env nest12) :=
  pending_second_proof y

theorem completed (y z : CVal Unit EOp (.base ())) :
    ((.ok z, FreeMonoid.of ⟨EOp.k2, (Code.input 0 : Code EOp), y⟩ * FreeMonoid.of ⟨EOp.k1, y, z⟩) :
      Except (CCall Unit EOp) (CVal Unit EOp (.base ())) × FreeMonoid (CEvent Unit EOp)) ∈
      obs (.base ()) (term (choicePrimitive (false : Bool) chE) env nest12) :=
  completed_proof y z

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.RawChoice.RawExample
