module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeTree.Disp.ANF.Pair.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeTree.Disp.ANF.Thms
import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeTree.Disp.ANF.Pair

/-! # Requests inside pair components

- `pair12_seq`: `(k1(x), k2(x))` is natively
  `let y = k1(x) in let z = k2(x) in (y, z)` (`EExpr.pair_seq`).
- `complete`: completeness from ordinary typings against the swapped
  sequencing (`EExpr.typed_iff`, no `CtorPure` premise).
- `order_separates` (and `_native`): the component order is observable.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PairExample

open LocallyNameless (AbortEquiv Derivation Equiv)
open Reply (Γ₀)
open Stop.Pure (ValidAt)
open EffectExample (EOp oneAtom)

theorem pair12_seq : Equiv (false : Bool) Γ₀ oneAtom pair12 seq12 PP :=
  EExpr.pair_seq (.op .bv) (.op .bv)

theorem complete (d₁ : Derivation EOp Γ₀ oneAtom pair12 PP) (d₂ : Derivation EOp Γ₀ oneAtom pair21 PP) :
    AbortEquiv (false : Bool) Γ₀ oneAtom pair12 pair21 PP ↔ ValidAt false d₁ d₂ :=
  EExpr.typed_iff EffectExample.ExampleProofs.pureSum EffectExample.ExampleProofs.pureShaped d₁ d₂

theorem order_separates (d₁ : Derivation EOp Γ₀ oneAtom pair12 PP)
    (d₂ : Derivation EOp Γ₀ oneAtom pair21 PP) : ¬ ValidAt false d₁ d₂ :=
  PairProofs.order_separates d₁ d₂

theorem order_separates_native : ¬ AbortEquiv (false : Bool) Γ₀ oneAtom pair12 pair21 PP :=
  PairProofs.order_separates_native

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PairExample
