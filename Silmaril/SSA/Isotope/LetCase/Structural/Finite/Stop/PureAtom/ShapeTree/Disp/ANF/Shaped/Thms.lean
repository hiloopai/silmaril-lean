module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeTree.Disp.ANF.Shaped.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeTree.Disp.ANF.Thms
import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeTree.Disp.ANF.Shaped

/-! # A declared-pure call with a sum inside a product result

`p : atom → atom × (unit + atom)` is compiled as a whole-shape dispatch
(`DispTree.ptest`); its fresh key is pinned to the whole shape symbol.
- `complete_fwd`, `complete_retest`: completeness from ordinary typings
  (`EExpr.typed_iff`, requiring only `PureSum`).
- `retest_equiv`, `retest_valid`: querying `p(x)` again after a request is
  the same as reusing the first answer, natively up to repair.
- `fwd_separates` (and `_native`): forwarding the nested payload `b` is
  distinguished from forwarding `a`.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapedExample

open LocallyNameless (AbortEquiv Derivation)
open Reply (Γ₀)
open Stop.Pure (ValidAt)

theorem complete_fwd (d₁ : Derivation SOp Γ₀ oneAtom fwd (.base ())) (d₂ : Derivation SOp Γ₀ oneAtom fwdA (.base ())) :
    AbortEquiv (false : Bool) Γ₀ oneAtom fwd fwdA (.base ()) ↔ ValidAt false d₁ d₂ :=
  EExpr.typed_iff (PureSum.inhabited ShapedProofs.pureSum) d₁ d₂

theorem complete_retest (d₁ : Derivation SOp Γ₀ oneAtom retest (.base ()))
    (d₂ : Derivation SOp Γ₀ oneAtom retestSame (.base ())) :
    AbortEquiv (false : Bool) Γ₀ oneAtom retest retestSame (.base ()) ↔ ValidAt false d₁ d₂ :=
  EExpr.typed_iff (PureSum.inhabited ShapedProofs.pureSum) d₁ d₂

theorem retest_equiv : AbortEquiv (false : Bool) Γ₀ oneAtom retest retestSame (.base ()) :=
  ShapedProofs.retest_equiv

theorem retest_valid (d₁ : Derivation SOp Γ₀ oneAtom retest (.base ()))
    (d₂ : Derivation SOp Γ₀ oneAtom retestSame (.base ())) : ValidAt false d₁ d₂ :=
  ShapedProofs.retest_valid d₁ d₂

theorem fwd_separates (d₁ : Derivation SOp Γ₀ oneAtom fwd (.base ())) (d₂ : Derivation SOp Γ₀ oneAtom fwdA (.base ())) :
    ¬ ValidAt false d₁ d₂ :=
  ShapedProofs.fwd_separates d₁ d₂

theorem fwd_separates_native : ¬ AbortEquiv (false : Bool) Γ₀ oneAtom fwd fwdA (.base ()) :=
  ShapedProofs.fwd_separates_native

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapedExample
