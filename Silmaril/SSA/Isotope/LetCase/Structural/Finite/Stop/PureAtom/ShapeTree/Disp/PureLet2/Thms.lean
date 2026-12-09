module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeTree.Disp.PureLet2.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeTree.Disp.Src.Thms
import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeTree.Disp.PureLet2

/-! # Destructuring a product-valued pure call

`let (a, b) = pp(x) in k` with `pp` declared pure and product-valued is a
`DispSrc.pureLet₂` witness: the caller gives the typing of `k` and a witness
for `k` read at the projections of `pp(x)` (`Free.call`, `Free.unpair`);
no product eta equation is supplied.
- `destr_src`, `swapped_src`, `explicitB_src`, `explicitA_src`: witnesses;
  the projections are used in a pure test key (`test(a)`) and as a later
  request argument (`keep(b)`).
- `destr_explicit`, `swapped_explicit`: destructuring is natively the
  explicit projections.
- `complete`: the two destructuring programs are repaired-equivalent exactly
  when valid.
- `swapped_separates` (and `_native`): keeping `a` instead of `b` separates.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PureLet2Example

open LocallyNameless (AbortEquiv Derivation Equiv)
open Reply (Γ₀)
open Stop.Pure (ValidAt)

theorem pureSum : PureSum (α := Unit) (Φ := LOp) false := ExampleProofs.pureSum

theorem destr_src : DispSrc (false : Bool) oneAtom .unit destr := ExampleProofs.destr_src
theorem swapped_src : DispSrc (false : Bool) oneAtom .unit swapped := ExampleProofs.swapped_src
theorem explicitB_src : DispSrc (false : Bool) oneAtom .unit explicitB := ExampleProofs.explicitB_src
theorem explicitA_src : DispSrc (false : Bool) oneAtom .unit explicitA := ExampleProofs.explicitA_src

theorem destr_explicit : Equiv (false : Bool) Γ₀ oneAtom destr explicitB .unit := ExampleProofs.destr_explicit
theorem swapped_explicit : Equiv (false : Bool) Γ₀ oneAtom swapped explicitA .unit :=
  ExampleProofs.swapped_explicit

theorem complete (d₁ : Derivation LOp Γ₀ oneAtom destr .unit) (d₂ : Derivation LOp Γ₀ oneAtom swapped .unit) :
    AbortEquiv (false : Bool) Γ₀ oneAtom destr swapped .unit ↔ ValidAt false d₁ d₂ :=
  DispSrc.dispSrc_iff pureSum d₁ d₂ destr_src swapped_src

theorem swapped_separates (d₁ : Derivation LOp Γ₀ oneAtom destr .unit)
    (d₂ : Derivation LOp Γ₀ oneAtom swapped .unit) : ¬ ValidAt false d₁ d₂ :=
  ExampleProofs.swapped_separates d₁ d₂

theorem swapped_separates_native : ¬ AbortEquiv (false : Bool) Γ₀ oneAtom destr swapped .unit :=
  ExampleProofs.swapped_separates_native

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PureLet2Example
