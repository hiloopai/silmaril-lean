module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.Branch.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreGen.Example.Defs

/-! # Tests on request replies

The signature has the pure test `test : () → unit + unit` and effectful
requests `r lo ≤ r hi : () → ()` that return an atom. The context has one input
atom `a`.

- `rep l`: `let x = r(a) in case test(x) of
   inl _ => (let y = r(x) in case test(x) of inl _ => y | inr _ => x)
   | inr _ => x`.
  The reply `x` is tested again after a further request;
- `once l`: the same with the repeated test resolved:
  `let x = r(a) in case test(x) of inl _ => (let y = r(x) in y) | inr _ => x`;
- `dropT l`: the second request dropped:
  `let x = r(a) in case test(x) of inl _ => x | inr _ => x`;
- `diff l`: the inner test is on the new reply `y` instead of `x`:
  `let x = r(a) in case test(x) of
   inl _ => (let y = r(x) in case test(y) of inl _ => y | inr _ => x)
   | inr _ => x`.
-/

@[expose] public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTestBranchExample

open LocallyNameless (Derivation Tm)
open Reply (Γ₀)
open PreTest (TSig)
open PreGenExample (Lv N)

/-- `test : () → unit + unit`, requests `() → ()`. -/
abbrev Sig := TSig Empty (fun e => e.elim) (fun e => e.elim) Unit (fun _ => Lv) (fun _ => N)
  (fun _ => N) ()

abbrev tst : Sig := TSig.test

abbrev r (l : Lv) : Sig := TSig.eprim () l

/-- One input atom `a`. -/
abbrev Δ₁ : BoundCtx (Ty Unit) 1 := BoundCtx.nil.snoc N

/-- The left branch of `rep l`: a further request, then the repeated test of `x`. -/
abbrev repL (l : Lv) : Tm Empty Sig 3 :=
  .let₁ (.op (r l) (.bv 1)) (.case (.op tst (.bv 2)) (.bv 1) (.bv 3))

abbrev rep (l : Lv) : Tm Empty Sig 1 :=
  .let₁ (.op (r l) (.bv 0)) (.case (.op tst (.bv 0)) (repL l) (.bv 1))

abbrev once (l : Lv) : Tm Empty Sig 1 :=
  .let₁ (.op (r l) (.bv 0)) (.case (.op tst (.bv 0)) (.let₁ (.op (r l) (.bv 1)) (.bv 0)) (.bv 1))

abbrev dropT (l : Lv) : Tm Empty Sig 1 :=
  .let₁ (.op (r l) (.bv 0)) (.case (.op tst (.bv 0)) (.bv 1) (.bv 1))

abbrev diff (l : Lv) : Tm Empty Sig 1 :=
  .let₁ (.op (r l) (.bv 0))
    (.case (.op tst (.bv 0)) (.let₁ (.op (r l) (.bv 1)) (.case (.op tst (.bv 0)) (.bv 1) (.bv 3)))
      (.bv 1))

abbrev dRep (l : Lv) : Derivation Sig Γ₀ Δ₁ (rep l) N :=
  .let₁ (.op (f := r l) (.bv (ι := 0)))
    (.case (.op (f := tst) (.bv (ι := 0)))
      (.let₁ (.op (f := r l) (.bv (ι := 1)))
        (.case (.op (f := tst) (.bv (ι := 2))) (.bv (ι := 1)) (.bv (ι := 3))))
      (.bv (ι := 1)))

abbrev dOnce (l : Lv) : Derivation Sig Γ₀ Δ₁ (once l) N :=
  .let₁ (.op (f := r l) (.bv (ι := 0)))
    (.case (.op (f := tst) (.bv (ι := 0))) (.let₁ (.op (f := r l) (.bv (ι := 1))) (.bv (ι := 0)))
      (.bv (ι := 1)))

abbrev dDrop (l : Lv) : Derivation Sig Γ₀ Δ₁ (dropT l) N :=
  .let₁ (.op (f := r l) (.bv (ι := 0)))
    (.case (.op (f := tst) (.bv (ι := 0))) (.bv (ι := 1)) (.bv (ι := 1)))

abbrev dDiff (l : Lv) : Derivation Sig Γ₀ Δ₁ (diff l) N :=
  .let₁ (.op (f := r l) (.bv (ι := 0)))
    (.case (.op (f := tst) (.bv (ι := 0)))
      (.let₁ (.op (f := r l) (.bv (ι := 1)))
        (.case (.op (f := tst) (.bv (ι := 0))) (.bv (ι := 1)) (.bv (ι := 3))))
      (.bv (ι := 1)))

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTestBranchExample
