module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeTree.Bind.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeTree.Thms
import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeTree.Bind.Example

/-! # A let-bound computation with a nested reply and a constructed return

- `prog_src`: `let z = m in k` has a `ShapeSrc` witness. `m` is a
  `ShapeComp` that tests `look(x)`, sends `fetch(y)` with the pinned payload,
  inspects the reply two levels deep and returns `inl b`, `inr c` or `inr x`;
  `k` is a witness at both shapes `inl u` and `inr w` of the bound value.
- `complete`: `src_iff` for `prog` against any source term with a witness.
  No normalized tree, equality or per-path replay is supplied.
- `prog_inlined`: `prog` is natively `inlined`, `k` written out at each
  return of `m`.
- `changed_separates` (and `_inlined`): keeping `a` instead of `b` differs,
  at the reply `inl (input 3, input 2)` to `fetch(input 1)` with
  `look(input 0) = inl (input 1)`.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeBindExample

open LocallyNameless (AbortEquiv Derivation Equiv Tm)
open Reply (Γ₀)
open Stop.Pure (ValidAt)

theorem pureSum : PureSum (α := Unit) (Φ := BdOp) false := ExampleProofs.pureSum

theorem m_comp : ShapeComp (false : Bool) oneAtom valTy m := ExampleProofs.m_comp

theorem prog_src : ShapeSrc (false : Bool) oneAtom .unit prog := ExampleProofs.prog_src

theorem complete {u : Tm Empty BdOp 1} (hu : ShapeSrc (false : Bool) oneAtom .unit u)
    (d₁ : Derivation BdOp Γ₀ oneAtom prog .unit) (d₂ : Derivation BdOp Γ₀ oneAtom u .unit) :
    AbortEquiv false Γ₀ oneAtom prog u .unit ↔ ValidAt false d₁ d₂ :=
  ExampleProofs.complete hu d₁ d₂

theorem prog_inlined : Equiv false Γ₀ oneAtom prog inlined .unit := ExampleProofs.prog_inlined

theorem changed_separates_inlined (d₁ : Derivation BdOp Γ₀ oneAtom inlined .unit)
    (d₂ : Derivation BdOp Γ₀ oneAtom changed .unit) : ¬ ValidAt false d₁ d₂ :=
  ExampleProofs.changed_separates_inlined d₁ d₂

theorem changed_separates (d₁ : Derivation BdOp Γ₀ oneAtom prog .unit)
    (d₂ : Derivation BdOp Γ₀ oneAtom changed .unit) : ¬ ValidAt false d₁ d₂ :=
  ExampleProofs.changed_separates d₁ d₂

theorem changed_separates_native : ¬ AbortEquiv false Γ₀ oneAtom prog changed .unit := fun h =>
  changed_separates (Classical.choice (Derivation.ofHasType (ExampleProofs.typed_prog)))
    (Classical.choice (Derivation.ofHasType ExampleProofs.changed_typed))
    (Stop.Pure.validAt_of_abortEquiv _ _ h)

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeBindExample
