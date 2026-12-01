module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.DeepSeg.Example.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.DeepSeg.Thms
import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.DeepSeg.Example

/-! # Three test segments around two requests

- `complete`: `deep_iff` at depth two applies to any programs whose first
  segment is `seg1F` or `seg1LF`, with `ok` leaves; for instance `base`,
  `progA`, `progAr` and `progB` (`fills_ok`).
- `orders_equal`, `orders_valid`: `progA` and `progB` test in different
  orders in segments 1 and 2, around the reachable payload-dependent
  request `relay(a)` and the reachable reply-dependent request `relay(b)`.
  They are natively, hence validly, equal: both equal `base`.
- `second_request_separates`: relaying `b` versus `r₁` at the second
  request separates. The admissible choice is
  `find(input 0) = inl (input 5)`, `find(input 7) = inl (input 8)`,
  `look(input 7) = inl (input 9)`, and the first reply is `input 7`.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.DeepSeg.Example

open LocallyNameless (AbortEquiv Derivation Equiv Tm)
open Reply (Γ₀)
open Stop.Pure (ValidAt validAt_of_abortEquiv)

theorem pureSum : PureSum (α := Unit) (Φ := DOp) false := ExampleProofs.pureSum

theorem tests_pure : seg1F.TestsPure false ∧ seg1LF.TestsPure false :=
  ⟨ExampleProofs.seg1F_pure, ExampleProofs.seg1LF_pure⟩

theorem fills_ok :
    seg1F.LOK K₂ base ∧ seg1F.LOK K₂ progA ∧ seg1F.LOK K₂ progAr ∧ seg1LF.LOK K₂ progB :=
  ⟨ExampleProofs.base_ok, ExampleProofs.progA_ok, ExampleProofs.progAr_ok, ExampleProofs.progB_ok⟩

theorem complete {T T' : TestTree DOp oneAtom oneAtom} (hT : T = seg1F ∨ T = seg1LF)
    (hT' : T' = seg1F ∨ T' = seg1LF) (F : T.LFill K₂) (F' : T'.LFill K₂) (hF : T.LOK _ F)
    (hF' : T'.LOK _ F') :
    AbortEquiv false Γ₀ oneAtom (T.term (.id _) (T.toFillL _ F)) (T'.term (.id _) (T'.toFillL _ F'))
        .unit ↔
      ValidAt false (T.derivation (.id _) (T.toFillL _ F)) (T'.derivation (.id _) (T'.toFillL _ F')) :=
  deep_iff pureSum 2 T T' F F'
    (by rcases hT with rfl | rfl; exacts [tests_pure.1, tests_pure.2])
    (by rcases hT' with rfl | rfl; exacts [tests_pure.1, tests_pure.2]) hF hF'

theorem orders_equal :
    Equiv false Γ₀ oneAtom (seg1F.term (.id _) (seg1F.toFillL K₂ progA))
      (seg1LF.term (.id _) (seg1LF.toFillL K₂ progB)) .unit :=
  ExampleProofs.orders_equal

theorem orders_valid :
    ValidAt false (seg1F.derivation (.id _) (seg1F.toFillL K₂ progA))
      (seg1LF.derivation (.id _) (seg1LF.toFillL K₂ progB)) :=
  validAt_of_abortEquiv _ _ (.equiv orders_equal)

theorem second_request_separates :
    ¬ ValidAt false (seg1F.derivation (.id _) (seg1F.toFillL K₂ progA))
      (seg1F.derivation (.id _) (seg1F.toFillL K₂ progAr)) :=
  ExampleProofs.second_request_separates

theorem second_request_separates_native :
    ¬ AbortEquiv false Γ₀ oneAtom (seg1F.term (.id _) (seg1F.toFillL K₂ progA))
      (seg1F.term (.id _) (seg1F.toFillL K₂ progAr)) .unit :=
  fun h => second_request_separates
    ((complete (.inl rfl) (.inl rfl) _ _ fills_ok.2.1 fills_ok.2.2.1).mp h)

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.DeepSeg.Example
