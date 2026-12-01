module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeTree.Example.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeTree.Thms
import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeTree.Example

/-! # Two nested shape requests with a re-test at a different depth

- `complete`: `tree_iff` for `prog retest`, which tests `look(a)` twice, the
  second time two shape requests deeper, against any shape tree, e.g.
  `prog pruned`, which tests it once.
- `retest_equal`: the two are natively equal. The pin `look(a) = inl y`, on a
  nested component of the first reply, reaches the branch of the second,
  payload-dependent request `fetch(b)` through two shape steps.
- `changed_separates` (and `_native`): keeping `b'` instead of `a'` in the
  innermost branch separates, by descent through both shape requests and
  the pin.
- `halt_observed`: `r ← halt(x)` has no reply shape, yet differs from `()`.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeTreeExample

open LocallyNameless (AbortEquiv Derivation Equiv Tm)
open Reply (Γ₀)
open Stop.Pure (ValidAt)

theorem pureSum : PureSum (α := Unit) (Φ := StOp) false := ExampleProofs.pureSum

theorem complete (Y : ShapeTree StOp oneAtom) (G : Y.Fill .unit) (hY : Y.OpsOK (false : Bool))
    (rY : Y.RetOK false G) (d₁ : Derivation StOp Γ₀ oneAtom ((prog retest).term (progF retestF)) .unit)
    (d₂ : Derivation StOp Γ₀ oneAtom (Y.term G) .unit) :
    AbortEquiv false Γ₀ oneAtom ((prog retest).term (progF retestF)) (Y.term G) .unit ↔ ValidAt false d₁ d₂ :=
  ExampleProofs.complete Y G hY rY d₁ d₂

theorem pruned_ok : (prog pruned).OpsOK (false : Bool) ∧ (prog pruned).RetOK false (progF prunedF) :=
  ⟨ExampleProofs.prog_ops ⟨ExampleProofs.keep_eff, fun _ => trivial⟩,
    ExampleProofs.prog_ret (ExampleProofs.keep_ret _)⟩

theorem retest_equal :
    Equiv false Γ₀ oneAtom ((prog retest).term (progF retestF)) ((prog pruned).term (progF prunedF)) .unit :=
  ExampleProofs.retest_equal

theorem changed_separates (d₂ : Derivation StOp Γ₀ oneAtom ((prog pruned).term (progF prunedF)) .unit)
    (d₃ : Derivation StOp Γ₀ oneAtom ((prog changed).term (progF changedF)) .unit) :
    ¬ ValidAt false d₂ d₃ :=
  ExampleProofs.changed_separates d₂ d₃

theorem changed_separates_native :
    ¬ AbortEquiv false Γ₀ oneAtom ((prog retest).term (progF retestF)) ((prog changed).term (progF changedF)) .unit :=
  ExampleProofs.changed_separates_native

theorem halt_observed (d₁ : Derivation StOp Γ₀ oneAtom (halts.term haltsF) .unit)
    (d₂ : Derivation StOp Γ₀ oneAtom (unitT.term unitF) .unit) : ¬ ValidAt false d₁ d₂ :=
  ExampleProofs.halt_observed d₁ d₂

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeTreeExample
