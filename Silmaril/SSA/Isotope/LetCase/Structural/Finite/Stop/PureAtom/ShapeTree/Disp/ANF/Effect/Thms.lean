module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeTree.Disp.ANF.Effect.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeTree.Disp.ANF.Thms
import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeTree.Disp.ANF.Effect

/-! # Requests in argument positions

- `nest12_bind`: `k1(k2(x))` is natively `let y = k2(x) in k1(y)`, by
  `letEta` and the argument law `bindOp` (requests in evaluation order).
- `complete`, `complete_case`: completeness from ordinary typings for
  `k1(k2(x))` against `k2(k1(x))`, and against an effectful `case`
  scrutinee (`EExpr.eff_iff`).
- `order_separates` (and `_native`): the two orders differ: their first
  requests are `k2` and `k1`.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.EffectExample

open LocallyNameless (AbortEquiv Derivation Equiv)
open Reply (Γ₀)
open Stop.Pure (ValidAt)

theorem nest12_bind : Equiv (false : Bool) Γ₀ oneAtom nest12 bind12 (.base ()) := ExampleProofs.nest12_bind

theorem complete (d₁ : Derivation EOp Γ₀ oneAtom nest12 (.base ())) (d₂ : Derivation EOp Γ₀ oneAtom nest21 (.base ())) :
    AbortEquiv (false : Bool) Γ₀ oneAtom nest12 nest21 (.base ()) ↔ ValidAt false d₁ d₂ :=
  EExpr.eff_iff ExampleProofs.pureSum ExampleProofs.pureShaped ExampleProofs.atomic d₁ d₂ trivial trivial

theorem complete_case (d₁ : Derivation EOp Γ₀ oneAtom nest12 (.base ()))
    (d₂ : Derivation EOp Γ₀ oneAtom caseEff (.base ())) :
    AbortEquiv (false : Bool) Γ₀ oneAtom nest12 caseEff (.base ()) ↔ ValidAt false d₁ d₂ :=
  EExpr.eff_iff ExampleProofs.pureSum ExampleProofs.pureShaped ExampleProofs.atomic d₁ d₂ trivial
    ⟨trivial, trivial, trivial⟩

theorem order_separates (d₁ : Derivation EOp Γ₀ oneAtom nest12 (.base ()))
    (d₂ : Derivation EOp Γ₀ oneAtom nest21 (.base ())) : ¬ ValidAt false d₁ d₂ :=
  ExampleProofs.order_separates d₁ d₂

theorem order_separates_native : ¬ AbortEquiv (false : Bool) Γ₀ oneAtom nest12 nest21 (.base ()) :=
  ExampleProofs.order_separates_native

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.EffectExample
