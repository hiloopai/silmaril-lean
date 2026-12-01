module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Recall.Example.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Recall.Thms
import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Recall.Example

/-! # Recalling a pure key after a request

- `progA_equal`: testing `find(x)` again after `relay(a)` and sending its
  payload is natively sending the earlier payload `a` (`progB`), by
  `step_recall_left`.
- `progC_equal`: `progC` tests `peek(x)` only after `relay(a)`. Inserting
  `peek(x)` before the request, as the common basis with a program testing
  it there would, and recalling it on both branches gives `progD`.
- `completeA`, `completeC`: `progA` and `progC` are compared with any
  `raggedKit` program, whatever its first segment, although they repeat a
  pure key after a request without mentioning the reply.
- `recalled_payload_separates`: sending the payload `p` of the later
  `peek(x)` is separated from sending `a`. The admissible choice is
  `find(input 0) = inl (input 5)`, `peek(input 0) = inl (input 9)`, and the
  reply is `input 7`.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Recall.Example

open LocallyNameless (AbortEquiv Derivation Equiv Tm)
open Reply (Γ₀)
open Stop.Pure (ValidAt validAt_of_abortEquiv)

theorem pureSum : PureSum (α := Unit) (Φ := RcOp) false := ExampleProofs.pureSum

theorem fills_ok :
    segF.LOK freeKit progA ∧ segF.LOK K₂ progB ∧ segF.LOK freeKit progC ∧ segFP.LOK K₂ progD :=
  ⟨ExampleProofs.progA_ok, ExampleProofs.progB_ok, ExampleProofs.progC_ok, ExampleProofs.progD_ok⟩

theorem progA_equal :
    Equiv false Γ₀ oneAtom (segF.term (.id _) (segF.toFillL _ progA))
      (segF.term (.id _) (segF.toFillL _ progB)) .unit :=
  ExampleProofs.progA_equal

theorem progC_equal :
    Equiv false Γ₀ oneAtom (segF.term (.id _) (segF.toFillL _ progC))
      (segFP.term (.id _) (segFP.toFillL _ progD)) .unit :=
  ExampleProofs.progC_equal

theorem completeA {k : Nat} {T' : TestTree RcOp oneAtom oneAtom}
    (F' : T'.LFill (raggedKit (C := (Ty.unit : Ty Unit)) (false : Bool) k))
    (hP' : T'.TestsPure false) (hF' : T'.LOK _ F') :
    AbortEquiv false Γ₀ oneAtom (segF.term (.id _) (segF.toFillL _ progA))
        (T'.term (.id _) (T'.toFillL _ F')) .unit ↔
      ValidAt false (segF.derivation (.id _) (segF.toFillL _ progA))
        (T'.derivation (.id _) (T'.toFillL _ F')) :=
  ExampleProofs.completeA F' hP' hF'

theorem completeC {k : Nat} {T' : TestTree RcOp oneAtom oneAtom}
    (F' : T'.LFill (raggedKit (C := (Ty.unit : Ty Unit)) (false : Bool) k))
    (hP' : T'.TestsPure false) (hF' : T'.LOK _ F') :
    AbortEquiv false Γ₀ oneAtom (segF.term (.id _) (segF.toFillL _ progC))
        (T'.term (.id _) (T'.toFillL _ F')) .unit ↔
      ValidAt false (segF.derivation (.id _) (segF.toFillL _ progC))
        (T'.derivation (.id _) (T'.toFillL _ F')) :=
  ExampleProofs.completeC F' hP' hF'

theorem progC_valid_progD :
    ValidAt false (segF.derivation (.id _) (segF.toFillL _ progC))
      (segFP.derivation (.id _) (segFP.toFillL _ progD)) :=
  validAt_of_abortEquiv _ _ (.equiv progC_equal)

theorem recalled_payload_separates :
    ¬ ValidAt false (segF.derivation (.id _) (segF.toFillL _ progC))
      (segF.derivation (.id _) (segF.toFillL _ progC')) :=
  ExampleProofs.recalled_payload_separates

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Recall.Example
