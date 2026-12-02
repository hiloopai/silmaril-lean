module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeTree.Disp.Example.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeTree.Disp.Thms
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeTree.Pin.Example.Thms
import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeTree.Disp.Example

/-! # A dispatched pair payload, re-tested after a request

`complete`: `disp_iff` for `retestT`, whose pure test dispatches the pair
payload of `pick(x)` by shape and repeats the key `pick(x)` after the
request `get(x)`, against any uniformly dispatched tree. Its side
conditions hold: tests are pure, requests effectful, leaves return.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.DispExample

open LocallyNameless (AbortEquiv Derivation)
open Reply (Γ₀)
open Stop.Pure (ValidAt)
open PinExample (RbOp oneAtom)

theorem retestT_ok : retestT.OpsOK (false : Bool) ∧ retestT.RetOK false (unitFill retestT) :=
  ⟨ExampleProofs.retestT_ops, ExampleProofs.unitFill_ret retestT⟩

theorem complete (Y : DispTree RbOp oneAtom) (G : Y.Fill .unit) (hY : Y.OpsOK (false : Bool))
    (rY : Y.RetOK false G) (d₁ : Derivation RbOp Γ₀ oneAtom (retestT.term (unitFill retestT)) .unit)
    (d₂ : Derivation RbOp Γ₀ oneAtom (Y.term G) .unit) :
    AbortEquiv false Γ₀ oneAtom (retestT.term (unitFill retestT)) (Y.term G) .unit ↔ ValidAt false d₁ d₂ :=
  DispTree.disp_iff (PureSum.inhabited PinExample.pureSum) retestT Y (unitFill retestT) G retestT_ok.1 hY retestT_ok.2 rY d₁ d₂

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.DispExample
