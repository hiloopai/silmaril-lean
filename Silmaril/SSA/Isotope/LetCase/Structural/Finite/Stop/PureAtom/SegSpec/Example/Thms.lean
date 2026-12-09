module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.SegSpec.Example.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.SegSpec.Thms
import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.SegSpec.Example

/-! # Repeated keys after a request

- `completeA`: `progA` repeats `find(x)` after `relay(a)`, below the fresh
  later case `peek(r)`. `seg2_iff_spine` compares it with any `oneKit`
  program, with any pure first segment.
- `completeC`, `completeCD`: `progC` tests `look(x)` only after the
  request. Compared with `progD`, which tests it before, the common basis
  pins `look(x)` before the request, and the later `look(x)` of `progC` is
  specialized at that pin.
- `repeat_payload_separates`, `added_payload_separates`: the payloads of
  the repeated keys are observed by a reachable later `send`. Sending `a'`
  versus `x`, and `b` versus `a`, separate.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.SegSpec.Example

open LocallyNameless (AbortEquiv Derivation Tm)
open Reply (Γ₀)
open Stop.Pure (ValidAt)

theorem pureSum : PureSum (α := Unit) (Φ := SsOp) false := ExampleProofs.pureSum

theorem fills_ok :
    segF.LOK KO progA ∧ segF.LOK KO progA' ∧ segF.LOK KO progC ∧ segF.LOK KO progC' ∧
      segFL.LOK KO progD :=
  ⟨ExampleProofs.progA_ok, ExampleProofs.progA'_ok, ExampleProofs.progC_ok, ExampleProofs.progC'_ok,
    ExampleProofs.progD_ok⟩

theorem completeA {T' : TestTree SsOp oneAtom oneAtom} (F' : T'.LFill KO) (hP' : T'.TestsPure false)
    (hF' : T'.LOK _ F') :
    AbortEquiv false Γ₀ oneAtom (segF.term (.id _) (segF.toFillL _ progA))
        (T'.term (.id _) (T'.toFillL _ F')) .unit ↔
      ValidAt false (segF.derivation (.id _) (segF.toFillL _ progA))
        (T'.derivation (.id _) (T'.toFillL _ F')) :=
  seg2_iff_spine pureSum segF T' progA F' ExampleProofs.segF_pure hP' fills_ok.1 hF'

theorem completeC {T' : TestTree SsOp oneAtom oneAtom} (F' : T'.LFill KO) (hP' : T'.TestsPure false)
    (hF' : T'.LOK _ F') :
    AbortEquiv false Γ₀ oneAtom (segF.term (.id _) (segF.toFillL _ progC))
        (T'.term (.id _) (T'.toFillL _ F')) .unit ↔
      ValidAt false (segF.derivation (.id _) (segF.toFillL _ progC))
        (T'.derivation (.id _) (T'.toFillL _ F')) :=
  seg2_iff_spine pureSum segF T' progC F' ExampleProofs.segF_pure hP' fills_ok.2.2.1 hF'

theorem completeCD :
    AbortEquiv false Γ₀ oneAtom (segF.term (.id _) (segF.toFillL _ progC))
        (segFL.term (.id _) (segFL.toFillL _ progD)) .unit ↔
      ValidAt false (segF.derivation (.id _) (segF.toFillL _ progC))
        (segFL.derivation (.id _) (segFL.toFillL _ progD)) :=
  completeC progD ExampleProofs.segFL_pure fills_ok.2.2.2.2

theorem repeat_payload_separates :
    ¬ ValidAt false (segF.derivation (.id _) (segF.toFillL _ progA))
      (segF.derivation (.id _) (segF.toFillL _ progA')) :=
  ExampleProofs.repeat_payload_separates

theorem repeat_payload_separates_native :
    ¬ AbortEquiv false Γ₀ oneAtom (segF.term (.id _) (segF.toFillL _ progA))
      (segF.term (.id _) (segF.toFillL _ progA')) .unit :=
  fun h => repeat_payload_separates ((completeA progA' ExampleProofs.segF_pure fills_ok.2.1).mp h)

theorem added_payload_separates :
    ¬ ValidAt false (segF.derivation (.id _) (segF.toFillL _ progC))
      (segF.derivation (.id _) (segF.toFillL _ progC')) :=
  ExampleProofs.added_payload_separates

theorem added_payload_separates_native :
    ¬ AbortEquiv false Γ₀ oneAtom (segF.term (.id _) (segF.toFillL _ progC))
      (segF.term (.id _) (segF.toFillL _ progC')) .unit :=
  fun h => added_payload_separates ((completeC progC' ExampleProofs.segF_pure fills_ok.2.2.2.1).mp h)

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.SegSpec.Example
