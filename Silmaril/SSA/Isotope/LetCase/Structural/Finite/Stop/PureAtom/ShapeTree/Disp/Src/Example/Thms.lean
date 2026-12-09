module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeTree.Disp.Src.Example.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeTree.Disp.Src.Thms
import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeTree.Disp.Src.Example

/-! # Source terms over a nested sum-of-product pure result

With `look(x) : (atom × atom) + (atom + unit)` declared pure:
- `orig_src`, `recon_src`, `retest_src`: the source programs are `DispSrc`
  witnesses, built from typing and their shape openings only. `orig` and
  `retest` bind the whole result and open it at every shape of both tags
  (pairs, and atoms or unit under `inr`); `recon` tests it and opens each
  payload.
- `orig_recon`: sending the whole bound result after the request `ping(x)`
  is natively sending the per-tag reconstruction.
- `retest_reuse`: testing `look(x)` again after the request is natively
  testing the bound result.
- `complete`: `orig` and `retest`, two independently given programs, are
  repaired-equivalent exactly when valid.
- `keep_separates` (and `_native`): keeping the other component of the pair
  payload separates, semantically and natively.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.SrcExample

open LocallyNameless (AbortEquiv Derivation Equiv)
open Reply (Γ₀)
open Stop.Pure (ValidAt)

theorem pureSum : PureSum (α := Unit) (Φ := SOp) false := ExampleProofs.pureSum

theorem orig_src : DispSrc (false : Bool) oneAtom .unit orig := ExampleProofs.orig_src
theorem recon_src : DispSrc (false : Bool) oneAtom .unit recon := ExampleProofs.recon_src
theorem retest_src : DispSrc (false : Bool) oneAtom .unit retest := ExampleProofs.retest_src

theorem orig_recon : Equiv (false : Bool) Γ₀ oneAtom orig recon .unit := ExampleProofs.orig_recon

theorem retest_reuse : Equiv (false : Bool) Γ₀ oneAtom retest retestQ .unit := ExampleProofs.retest_reuse

theorem complete (d₁ : Derivation SOp Γ₀ oneAtom orig .unit) (d₂ : Derivation SOp Γ₀ oneAtom retest .unit) :
    AbortEquiv (false : Bool) Γ₀ oneAtom orig retest .unit ↔ ValidAt false d₁ d₂ :=
  DispSrc.dispSrc_iff pureSum d₁ d₂ orig_src retest_src

theorem keep_separates (dA : Derivation SOp Γ₀ oneAtom keepA .unit)
    (dB : Derivation SOp Γ₀ oneAtom keepB .unit) : ¬ ValidAt false dA dB :=
  ExampleProofs.keep_separates dA dB

theorem keep_separates_native : ¬ AbortEquiv (false : Bool) Γ₀ oneAtom keepA keepB .unit :=
  ExampleProofs.keep_separates_native

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.SrcExample
