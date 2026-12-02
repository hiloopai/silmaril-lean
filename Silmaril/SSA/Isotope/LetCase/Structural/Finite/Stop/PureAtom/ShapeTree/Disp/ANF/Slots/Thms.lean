module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeTree.Disp.ANF.Slots.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeTree.Disp.ANF.Thms
import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeTree.Disp.ANF.Slots

/-! # Requests over compound input slots

- `complete`: completeness from ordinary typings over a product, an atom and
  a nested sum (`EExpr.eff_iff`), for terms with nested requests under
  `let₂` and two levels of `case`.
- `order_separates` (and `_native`): the two request orders separate there:
  at `w = inl ()`, `p = (x, x)` the terms reduce natively to `k1(k2(x))` and
  `k2(k1(x))`.
- `complete_empty`, `empty_equiv`, `empty_valid`: at an `empty` input slot,
  which has no shapes, the same orders are equivalent and valid.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.SlotsExample

open LocallyNameless (AbortEquiv Derivation)
open Reply (Γ₀)
open Stop.Pure (ValidAt)
open EffectExample (EOp)

theorem complete (d₁ : Derivation EOp Γ₀ slots split12 (.base ()))
    (d₂ : Derivation EOp Γ₀ slots split21 (.base ())) :
    AbortEquiv (false : Bool) Γ₀ slots split12 split21 (.base ()) ↔ ValidAt false d₁ d₂ :=
  EExpr.eff_iff EffectExample.ExampleProofs.pureSum EffectExample.ExampleProofs.pureShaped d₁ d₂
    ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩ ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem order_separates (d₁ : Derivation EOp Γ₀ slots split12 (.base ()))
    (d₂ : Derivation EOp Γ₀ slots split21 (.base ())) : ¬ ValidAt false d₁ d₂ :=
  SlotsProofs.order_separates d₁ d₂

theorem order_separates_native : ¬ AbortEquiv (false : Bool) Γ₀ slots split12 split21 (.base ()) :=
  SlotsProofs.order_separates_native

theorem complete_empty (d₁ : Derivation EOp Γ₀ emptySlot nest12e (.base ()))
    (d₂ : Derivation EOp Γ₀ emptySlot nest21e (.base ())) :
    AbortEquiv (false : Bool) Γ₀ emptySlot nest12e nest21e (.base ()) ↔ ValidAt false d₁ d₂ :=
  EExpr.eff_iff EffectExample.ExampleProofs.pureSum EffectExample.ExampleProofs.pureShaped d₁ d₂
    trivial trivial

theorem empty_equiv : AbortEquiv (false : Bool) Γ₀ emptySlot nest12e nest21e (.base ()) :=
  SlotsProofs.empty_equiv

theorem empty_valid (d₁ : Derivation EOp Γ₀ emptySlot nest12e (.base ()))
    (d₂ : Derivation EOp Γ₀ emptySlot nest21e (.base ())) : ValidAt false d₁ d₂ :=
  SlotsProofs.empty_valid d₁ d₂

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.SlotsExample
