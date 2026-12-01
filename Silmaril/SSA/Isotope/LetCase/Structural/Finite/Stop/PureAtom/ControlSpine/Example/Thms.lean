module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ControlSpine.Example.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ControlSpine.Thms
import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ControlSpine.Example

/-! # Different terminal spines after a lookup

The shared tree is `case find(x) of inl a ⇒ leaf | inr _ ⇒ leaf`. Each
program supplies its own terminal spine at the left leaf.
- `complete`: `ControlTree.spine_iff` applies to any `SpineOK` fills.
- `dead_coincide`, `dead_valid`: `ping(a); send(a)` and
  `ping(a); send(x); send(x)` differ after `ping`, which never replies. They
  are natively, hence validly, equal.
- `input_ne_payload`: changing the reachable argument of `send` from the
  input `x` to the payload `a` separates the programs. The proof uses the
  admissible choice `find(input 0) = inl (input 5)`.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ControlSpine.Example

open LocallyNameless (AbortEquiv Derivation Tm)
open Reply (Γ₀)
open Stop.Pure (ValidAt validAt_of_abortEquiv)

theorem pureSum : PureSum (α := Unit) (Φ := PingOp) false := ExampleProofs.pureSum

theorem keysOK : tree.KeysOK false .root := ExampleProofs.keysOK

theorem complete (F F' : tree.SpineFill .unit) (hF : tree.SpineOK false F)
    (hF' : tree.SpineOK false F') :
    AbortEquiv false Γ₀ oneAtom (tree.spineTerm F) (tree.spineTerm F') .unit ↔
      ValidAt false (tree.spineDerivation F) (tree.spineDerivation F') :=
  ControlTree.spine_iff pureSum tree F F' keysOK hF hF'

theorem fills_ok :
    tree.SpineOK false (fill pingThenA) ∧ tree.SpineOK false (fill pingThenX) ∧
      tree.SpineOK false (fill sendInput) ∧ tree.SpineOK false (fill sendPayload) :=
  ⟨ExampleProofs.fill_ok ExampleProofs.pingThenA_ok, ExampleProofs.fill_ok ExampleProofs.pingThenX_ok,
    ExampleProofs.fill_ok ExampleProofs.sendInput_ok, ExampleProofs.fill_ok ExampleProofs.sendPayload_ok⟩

theorem dead_coincide :
    AbortEquiv false Γ₀ oneAtom (tree.spineTerm (fill pingThenA)) (tree.spineTerm (fill pingThenX))
      .unit :=
  ExampleProofs.dead_coincide

theorem dead_valid :
    ValidAt false (tree.spineDerivation (fill pingThenA)) (tree.spineDerivation (fill pingThenX)) :=
  (complete _ _ fills_ok.1 fills_ok.2.1).mp dead_coincide

theorem input_ne_payload :
    ¬ ValidAt false (tree.spineDerivation (fill sendInput)) (tree.spineDerivation (fill sendPayload)) :=
  ExampleProofs.input_ne_payload

theorem input_ne_payload_native :
    ¬ AbortEquiv false Γ₀ oneAtom (tree.spineTerm (fill sendInput)) (tree.spineTerm (fill sendPayload))
      .unit :=
  fun h => input_ne_payload ((complete _ _ fills_ok.2.2.1 fills_ok.2.2.2).mp h)

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ControlSpine.Example
