module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Phase.Example.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Phase.Thms
import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Phase.Example

/-! # A later test over an earlier slot

- `lookKey_exceeds`: after the request `r ← relay(a)`, `progA` tests
  `look(x)`, which mentions only the input. It satisfies the checked rank
  condition at depth `1`, but not `UsesTop`, which is the rank-zero
  condition. So `ragged_iff` does not apply and `phase_iff` does.
- `complete`: `phase_iff` compares `progA` with any `segPF` or `segF`
  program with `ok` leaves at bound `2`, for instance `progB` and `progC`
  (`fills_ok`). `progB` tests `peek(x)`, which `progA` omits: the common
  basis pins it on `progA`'s path too, and `look(x)` avoids it.
- `added_test_equal`, `added_test_valid`: `progB` is natively, hence
  validly, equal to `progA`.
- `later_payload_separates`: sending the payload `b` of the later
  `look(x)` is separated from sending the earlier payload `a`. The
  admissible choice is `find(input 0) = inl (input 5)`,
  `look(input 0) = inl (input 9)`, and the reply is `input 7`.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Phase.Example

open LocallyNameless (AbortEquiv Derivation Equiv Tm)
open Reply (Γ₀)
open Stop.Pure (ValidAt validAt_of_abortEquiv)

theorem pureSum : PureSum (α := Unit) (Φ := PhOp) false := ExampleProofs.pureSum

theorem lookKey_mem : lookKey ∈ stepA.next.keys := ExampleProofs.lookKey_mem

theorem lookKey_exceeds :
    RankOK rk 1 lookKey ∧ ¬ lookKey.UsesTop ∧
      ¬ RankOK (fun _ => (0 : Nat)) 1 lookKey :=
  ExampleProofs.lookKey_exceeds

theorem fills_ok :
    segF.LOK (PK 0 2) progA ∧ segPF.LOK (PK 0 2) progB ∧ segF.LOK (PK 0 2) progC :=
  ⟨ExampleProofs.progA_ok, ExampleProofs.progB_ok, ExampleProofs.progC_ok⟩

theorem complete {T' : TestTree PhOp oneAtom oneAtom} (hT' : T' = segF ∨ T' = segPF)
    (F' : T'.LFill (PK 0 2)) (hF' : T'.LOK _ F') :
    AbortEquiv false Γ₀ oneAtom (segF.term (.id _) (segF.toFillL _ progA))
        (T'.term (.id _) (T'.toFillL _ F')) .unit ↔
      ValidAt false (segF.derivation (.id _) (segF.toFillL _ progA))
        (T'.derivation (.id _) (T'.toFillL _ F')) :=
  phase_iff pureSum rk 0 2 2 segF T' progA F' ExampleProofs.segF_pure
    (by rcases hT' with rfl | rfl; exacts [ExampleProofs.segF_pure, ExampleProofs.segPF_pure])
    ExampleProofs.segF_rank
    (by rcases hT' with rfl | rfl; exacts [ExampleProofs.segF_rank, ExampleProofs.segPF_rank])
    fills_ok.1 hF'

theorem added_test_equal :
    Equiv false Γ₀ oneAtom (segPF.term (.id _) (segPF.toFillL _ progB))
      (segF.term (.id _) (segF.toFillL _ progA)) .unit :=
  ExampleProofs.progB_equal

theorem added_test_valid :
    ValidAt false (segF.derivation (.id _) (segF.toFillL _ progA))
      (segPF.derivation (.id _) (segPF.toFillL _ progB)) :=
  validAt_of_abortEquiv _ _ (.equiv added_test_equal.symm)

theorem later_payload_separates :
    ¬ ValidAt false (segF.derivation (.id _) (segF.toFillL _ progA))
      (segF.derivation (.id _) (segF.toFillL _ progC)) :=
  ExampleProofs.later_payload_separates

theorem later_payload_separates_native :
    ¬ AbortEquiv false Γ₀ oneAtom (segF.term (.id _) (segF.toFillL _ progA))
      (segF.term (.id _) (segF.toFillL _ progC)) .unit :=
  fun h => later_payload_separates ((complete (.inl rfl) progC fills_ok.2.2).mp h)

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Phase.Example
