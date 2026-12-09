module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreGen.Example.Defs

/-! # A pure test on two input atoms

The signature has the pure test `test : () → unit + unit` and the effectful
primitives `lo ≤ hi : () → unit`. The context has two input atoms: `x` is `bv 1`
and `y` is `bv 0`. Under one binder they are `bv 2` and `bv 1`.

- `use l z` is `case test(z) of inl _ => l(z) | inr _ => ()`;
- `rep l` tests `x` again below the request `l(x)`:
  `case test(x) of inl _ => (let _ = l(x) in case test(x) of inl _ => l(x) | inr _ => ()) | inr _ => ()`;
- `once l` is the same with the repeated test resolved:
  `case test(x) of inl _ => (let _ = l(x) in l(x)) | inr _ => ()`;
- `after l` makes the request before the test:
  `let _ = l(x) in case test(x) of inl _ => l(x) | inr _ => ()`.
-/

@[expose] public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTestExample

open LocallyNameless (Derivation Tm)
open Reply (Γ₀)
open PreTest (TSig)
open PreGenExample (Lv N)

/-- `test : () → unit + unit`, primitives `() → unit`. -/
abbrev Sig := TSig Empty (fun e => e.elim) (fun e => e.elim) Unit (fun _ => Lv) (fun _ => N)
  (fun _ => Ty.unit) ()

abbrev tOp : Sig := TSig.test

abbrev req (l : Lv) : Sig := TSig.eprim () l

/-- `x : (), y : ()`. -/
abbrev Δ₂ : BoundCtx (Ty Unit) 2 := (BoundCtx.nil.snoc N).snoc N

abbrev ix : Fin 2 := 1
abbrev iy : Fin 2 := 0

/-- `case test(z) of inl _ => l(z) | inr _ => ()`. -/
abbrev use (l : Lv) (z : Fin 2) : Tm Empty Sig 2 :=
  .case (.op tOp (.bv z)) (.op (req l) (.bv z.succ)) .unit

theorem Δ₂_get (z : Fin 2) : Δ₂.get z = N := by
  fin_cases z <;> rfl

abbrev dUse (l : Lv) (z : Fin 2) : Derivation Sig Γ₀ Δ₂ (use l z) Ty.unit :=
  .case (.op (f := tOp) (varDerivation z (Δ₂_get z)))
    (.op (f := req l) (varDerivation (Δ := Δ₂.snoc Ty.unit) z.succ (Δ₂_get z))) .unit

/-- `case test(x) of inl _ => (let _ = l(x) in case test(x) of inl _ => l(x) | inr _ => ()) | inr _ => ()`. -/
abbrev rep (l : Lv) : Tm Empty Sig 2 :=
  .case (.op tOp (.bv 1))
    (.let₁ (.op (req l) (.bv 2)) (.case (.op tOp (.bv 3)) (.op (req l) (.bv 4)) .unit)) .unit

abbrev dRep (l : Lv) : Derivation Sig Γ₀ Δ₂ (rep l) Ty.unit :=
  .case (.op (f := tOp) (.bv (ι := 1)))
    (.let₁ (.op (f := req l) (.bv (ι := 2)))
      (.case (.op (f := tOp) (.bv (ι := 3))) (.op (f := req l) (.bv (ι := 4))) .unit)) .unit

/-- `case test(x) of inl _ => (let _ = l(x) in l(x)) | inr _ => ()`. -/
abbrev once (l : Lv) : Tm Empty Sig 2 :=
  .case (.op tOp (.bv 1)) (.let₁ (.op (req l) (.bv 2)) (.op (req l) (.bv 3))) .unit

abbrev dOnce (l : Lv) : Derivation Sig Γ₀ Δ₂ (once l) Ty.unit :=
  .case (.op (f := tOp) (.bv (ι := 1)))
    (.let₁ (.op (f := req l) (.bv (ι := 2))) (.op (f := req l) (.bv (ι := 3)))) .unit

/-- `let _ = l(x) in case test(x) of inl _ => l(x) | inr _ => ()`. -/
abbrev after (l : Lv) : Tm Empty Sig 2 :=
  .let₁ (.op (req l) (.bv 1)) (.case (.op tOp (.bv 2)) (.op (req l) (.bv 3)) .unit)

abbrev dAfter (l : Lv) : Derivation Sig Γ₀ Δ₂ (after l) Ty.unit :=
  .let₁ (.op (f := req l) (.bv (ι := 1)))
    (.case (.op (f := tOp) (.bv (ι := 2))) (.op (f := req l) (.bv (ι := 3))) .unit)

/-- `case test(x) of inl _ => (let _ = l(x) in l(x)) | inr _ => (let _ = l(x) in ())`. -/
abbrev before (l : Lv) : Tm Empty Sig 2 :=
  .case (.op tOp (.bv 1)) (.let₁ (.op (req l) (.bv 2)) (.op (req l) (.bv 3)))
    (.let₁ (.op (req l) (.bv 2)) .unit)

abbrev dBefore (l : Lv) : Derivation Sig Γ₀ Δ₂ (before l) Ty.unit :=
  .case (.op (f := tOp) (.bv (ι := 1)))
    (.let₁ (.op (f := req l) (.bv (ι := 2))) (.op (f := req l) (.bv (ι := 3))))
    (.let₁ (.op (f := req l) (.bv (ι := 2))) .unit)

/-- Both input slots are tested. -/
abbrev S₂ : List (Fin 2) := [1, 0]

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTestExample
