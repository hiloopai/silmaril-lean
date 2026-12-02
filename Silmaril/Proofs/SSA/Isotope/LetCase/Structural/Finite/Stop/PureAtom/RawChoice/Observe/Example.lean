module

public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.RawChoice.Observe
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.RawChoice.Example.Thms

/-! # Proofs for typed finite histories of a two-call erased term -/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.RawChoice.RawExample

open EffectExample (EOp)
open LambdaSSA.Semantics.Interaction (Event term)
open Silmaril.Isotope.Semantics (encodeValue)

set_option backward.isDefEq.respectTransparency false

abbrev in0 : CVal Unit EOp (.base ()) := (Code.input 0 : Code EOp)

/-- The erased `k1(k2(x))` has exactly the histories of the typed run
`pending k2 x >>= pending k1`. -/
theorem nest12_obs_proof :
    obs (.base ()) (term (choicePrimitive (false : Bool) chE) env nest12) =
      (pending (α := Unit) EOp.k2 in0 >>= fun y => pending EOp.k1 y).outcomes := by
  rw [nest12_tree]
  exact obs_request_bind_proof (f := EOp.k2) in0 _ _ (fun y => obs_request_proof (f := EOp.k1) y)

theorem pending_first_proof :
    ((.error ⟨EOp.k2, in0⟩, 1) : Except (CCall Unit EOp) (CVal Unit EOp (.base ())) × FreeMonoid (CEvent Unit EOp)) ∈
      obs (.base ()) (term (choicePrimitive (false : Bool) chE) env nest12) := by
  rw [nest12_tree]
  exact .pend EOp.k2 in0 _ rfl

theorem pending_second_proof (y : CVal Unit EOp (.base ())) :
    ((.error ⟨EOp.k1, y⟩, FreeMonoid.of ⟨EOp.k2, in0, y⟩) :
      Except (CCall Unit EOp) (CVal Unit EOp (.base ())) × FreeMonoid (CEvent Unit EOp)) ∈
      obs (.base ()) (term (choicePrimitive (false : Bool) chE) env nest12) := by
  rw [nest12_tree]
  have h := TObs.step (A := .base ()) EOp.k2 in0 (fun y => Silmaril.Elgot.ITree.vis (Event.call EOp.k1 y) pure) y rfl
    (.pend EOp.k1 y pure rfl)
  rwa [mul_one] at h

theorem completed_proof (y z : CVal Unit EOp (.base ())) :
    ((.ok z, FreeMonoid.of ⟨EOp.k2, in0, y⟩ * FreeMonoid.of ⟨EOp.k1, y, z⟩) :
      Except (CCall Unit EOp) (CVal Unit EOp (.base ())) × FreeMonoid (CEvent Unit EOp)) ∈
      obs (.base ()) (term (choicePrimitive (false : Bool) chE) env nest12) := by
  rw [nest12_tree]
  have h := TObs.step (A := .base ()) EOp.k2 in0 (fun y => Silmaril.Elgot.ITree.vis (Event.call EOp.k1 y) pure) y rfl
    (TObs.step EOp.k1 y pure z rfl (.ret z rfl))
  rwa [mul_one] at h

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.RawChoice.RawExample
