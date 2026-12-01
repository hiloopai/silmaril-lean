module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Ragged.Example.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Ragged.Thms
import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Ragged.Example

/-! # Different request depths after an empty reply

- `complete`: `ragged_iff` compares `progP` (bound 2) with any `segLF`
  program of bound 1, for instance `progQ` and `progR` (`fills_ok`).
- `depths_equal`, `depths_valid`: `progP` and `progQ` test `find(x)` and
  `look(x)` in different orders. After the shared reachable request
  `halt(a)`, whose reply is empty, `progP` issues `relay(x)` and `progQ`
  returns. They are natively, hence validly, equal.
- `request_ne_return`: `progR` returns where `progP` requests `halt(a)`, and
  is separated. The admissible choice is `find(input 0) = inl (input 5)`,
  `look(input 0) = inl (input 6)`.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Ragged.Example

open LocallyNameless (AbortEquiv Derivation Tm)
open Reply (Γ₀)
open Stop.Pure (ValidAt validAt_of_abortEquiv)

theorem pureSum : PureSum (α := Unit) (Φ := RagOp) false := ExampleProofs.pureSum

theorem fills_ok : segFL.LOK K₂ progP ∧ segLF.LOK K₁ progQ ∧ segLF.LOK K₁ progR :=
  ⟨ExampleProofs.progP_ok, ExampleProofs.progQ_ok, ExampleProofs.progR_ok⟩

theorem complete (F' : segLF.LFill K₁) (hF' : segLF.LOK _ F') :
    AbortEquiv false Γ₀ oneAtom (segFL.term (.id _) (segFL.toFillL _ progP))
        (segLF.term (.id _) (segLF.toFillL _ F')) .unit ↔
      ValidAt false (segFL.derivation (.id _) (segFL.toFillL _ progP))
        (segLF.derivation (.id _) (segLF.toFillL _ F')) :=
  ragged_iff pureSum 2 1 segFL segLF progP F' ExampleProofs.segFL_pure ExampleProofs.segLF_pure
    fills_ok.1 hF'

theorem depths_equal :
    AbortEquiv false Γ₀ oneAtom (segFL.term (.id _) (segFL.toFillL K₂ progP))
      (segLF.term (.id _) (segLF.toFillL K₁ progQ)) .unit :=
  ExampleProofs.depths_equal

theorem depths_valid :
    ValidAt false (segFL.derivation (.id _) (segFL.toFillL K₂ progP))
      (segLF.derivation (.id _) (segLF.toFillL K₁ progQ)) :=
  validAt_of_abortEquiv _ _ depths_equal

theorem request_ne_return :
    ¬ ValidAt false (segFL.derivation (.id _) (segFL.toFillL K₂ progP))
      (segLF.derivation (.id _) (segLF.toFillL K₁ progR)) :=
  ExampleProofs.request_ne_return

theorem request_ne_return_native :
    ¬ AbortEquiv false Γ₀ oneAtom (segFL.term (.id _) (segFL.toFillL K₂ progP))
      (segLF.term (.id _) (segLF.toFillL K₁ progR)) .unit :=
  fun h => request_ne_return ((complete progR fills_ok.2.2).mp h)

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Ragged.Example
