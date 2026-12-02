module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeTree.Disp.ANF.Inhabited.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeTree.Disp.ANF.Thms
import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeTree.Disp.ANF.Inhabited

/-! # A declared-pure call whose result contains an avoidable `empty`

`g : atom → (atom × empty) + atom` is outside `PureSum` (`not_pureSum`) but
inside `PureInhabited` (`pureInhabited`), so `EExpr.typed_iff` applies.
- `dead_equiv`, `dead_valid`: the `inl` branch, whose payload contains
  `empty`, is dead: `k(x)` there is natively `abort` of the payload.
- `live_separates` (and `_native`): the `inr` payload is observed: replacing
  it by `x` separates.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.InhabitedExample

open LocallyNameless (AbortEquiv Derivation)
open Reply (Γ₀)
open Stop.Pure (ValidAt)

theorem pureInhabited : PureInhabited (α := Unit) (Φ := IOp) false := InhabitedProofs.pureInhabited

theorem not_pureSum : ¬ PureSum (α := Unit) (Φ := IOp) false := InhabitedProofs.not_pureSum

theorem complete (d₁ : Derivation IOp Γ₀ oneAtom deadK (.base ())) (d₂ : Derivation IOp Γ₀ oneAtom liveX (.base ())) :
    AbortEquiv (false : Bool) Γ₀ oneAtom deadK liveX (.base ()) ↔ ValidAt false d₁ d₂ :=
  EExpr.typed_iff pureInhabited d₁ d₂

theorem dead_equiv : AbortEquiv (false : Bool) Γ₀ oneAtom deadK deadAbort (.base ()) :=
  InhabitedProofs.dead_equiv

theorem dead_valid (d₁ : Derivation IOp Γ₀ oneAtom deadK (.base ()))
    (d₂ : Derivation IOp Γ₀ oneAtom deadAbort (.base ())) : ValidAt false d₁ d₂ :=
  InhabitedProofs.dead_valid d₁ d₂

theorem live_separates (d₁ : Derivation IOp Γ₀ oneAtom deadK (.base ()))
    (d₂ : Derivation IOp Γ₀ oneAtom liveX (.base ())) : ¬ ValidAt false d₁ d₂ :=
  InhabitedProofs.live_separates d₁ d₂

theorem live_separates_native : ¬ AbortEquiv (false : Bool) Γ₀ oneAtom deadK liveX (.base ()) :=
  InhabitedProofs.live_separates_native

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.InhabitedExample
