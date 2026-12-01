module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Closure.Example.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Closure.Thms
import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Closure.Example

/-! # Three test segments around two requests, as control trees

- `completeXY`: `ctl_iff` applies directly to `progX` and `progY`. In
  `progX`, `look(x)` is tested only after the second request; in `progY`, it
  is tested before it. No rank, `UsesTop` or avoidance condition is needed.
- `progX_equal`, `progX_valid`: `progX` is natively, hence validly, equal to
  `progY`.
- `repeat_payload_separates`, `repeat_payload_separates_native`: sending the
  payload `c` of `progX`'s later `look(x)` is separated from sending `b`
  (`progX'`). The admissible choice is `find(input 0) = inl (input 5)`,
  `find(input 7) = inl (input 8)`, `look(input 0) = inl (input 9)`, and the
  replies are `input 7` and `input 11`.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Closure.Example

open LocallyNameless (AbortEquiv Derivation Equiv Tm)
open Reply (Γ₀)
open Stop.Pure (ValidAt validAt_of_abortEquiv)

theorem pureSum : PureSum (α := Unit) (Φ := ClOp) false := ExampleProofs.pureSum

theorem programs_ok :
    progX.OpsOK false ∧ progX'.OpsOK false ∧ progY.OpsOK false ∧
      progX.RetOK false fillX ∧ progX'.RetOK false fillX' ∧ progY.RetOK false fillY :=
  ⟨ExampleProofs.opsX, ExampleProofs.opsX', ExampleProofs.opsY, ExampleProofs.retX,
    ExampleProofs.retX', ExampleProofs.retY⟩

theorem completeXY :
    AbortEquiv false Γ₀ oneAtom (progX.term fillX) (progY.term fillY) .unit ↔
      ValidAt false (progX.derivation fillX) (progY.derivation fillY) :=
  ctl_iff pureSum progX progY fillX fillY programs_ok.1 programs_ok.2.2.1 programs_ok.2.2.2.1
    programs_ok.2.2.2.2.2

theorem progX_equal : Equiv false Γ₀ oneAtom (progX.term fillX) (progY.term fillY) .unit :=
  ExampleProofs.progX_equal

theorem progX_valid : ValidAt false (progX.derivation fillX) (progY.derivation fillY) :=
  validAt_of_abortEquiv _ _ (.equiv progX_equal)

theorem repeat_payload_separates :
    ¬ ValidAt false (progX.derivation fillX) (progX'.derivation fillX') :=
  ExampleProofs.repeat_payload_separates

theorem repeat_payload_separates_native :
    ¬ AbortEquiv false Γ₀ oneAtom (progX.term fillX) (progX'.term fillX') .unit :=
  ExampleProofs.repeat_payload_separates_native

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Closure.Example
