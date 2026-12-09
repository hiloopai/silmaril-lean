module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.KTree.Norm.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.KTree.ReqExample.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.BTree.NormExample.Defs

/-! # Computed generator keys before and after a nested reply

The signature of `PreTestKTreeReqExample`: a pure generator `g : () → ()`,
requests `r : () → (() × ()) + unit` and `s : () → ()`, one input `a`.

`t l m`, hand-written syntax that **binds** the generator result `g(a)`, tests
it before a request with a nested reply, and tests `g(y)` on the reply's first
component after it:

  `let z = g(a) in`
  `case test(z) of`
  `  inl _ => let x = r_l(a) in case x of`
  `      inl p => let (y, w) = p in`
  `        case test(g(y)) of inl _ => (let v = s_m(w) in v) | inr _ => y`
  `    | inr _ => a`
  `| inr _ => a`

`tA l m` changes the second test to `test(g(a))`. Their keyed trees are
computed by `KTree.knorm` under the identity assignment `σa`; the expected
results are `tOne` and `tSwap` of `PreTestKTreeReqExample`.
-/

@[expose] public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTestKTreeNormExample

open LocallyNameless (Derivation Tm)
open Reply (Γ₀)
open PreTest (KTree TSig FAssign)
open PreProd (PrSig)
open PreGenExample (Lv N)
open PreTestShapeReplyExample (R Δa)
open PreTestKTreeReqExample (Sig)

set_option backward.isDefEq.respectTransparency false

/-- `g`. -/
abbrev g : Sig := PrSig.gen ()
/-- `r_l`. -/
abbrev r (l : Lv) : Sig := TSig.eprim true l
/-- `s_m`. -/
abbrev s (m : Lv) : Sig := TSig.eprim false m

/-! ## Terms -/

/-- `case test(k) of inl _ => (let v = s_m(w) in v) | inr _ => y`, over a
context ending in `y, w` (`w` is `bv 0`), with the key term `k`. -/
abbrev inner (m : Lv) {n : Nat} (k : Tm Empty Sig (n + 2)) : Tm Empty Sig (n + 2) :=
  .case (.op TSig.test k) (.let₁ (.op (s m) (.bv 1)) (.bv 0)) (.bv 2)

/-- The whole term, with the key term `k` of the second test (over
`w, y, p, x, _, z, a`). -/
abbrev tK (l m : Lv) (k : Tm Empty Sig 7) : Tm Empty Sig 1 :=
  .let₁ (.op g (.bv 0))
    (.case (.op TSig.test (.bv 0))
      (.let₁ (.op (r l) (.bv 2))
        (.case (.bv 0) (.let₂ (.bv 0) (inner m k)) (.bv 4)))
      (.bv 2))

/-- The second test on `g(y)`, the reply's first component. -/
abbrev t (l m : Lv) : Tm Empty Sig 1 := tK l m (.op g (.bv 1))

/-- The second test on `g(a)`. -/
abbrev tA (l m : Lv) : Tm Empty Sig 1 := tK l m (.op g (.bv 6))

/-! ## Derivations -/

/-- The context `a, z, _, x, p, y, w` of the second test. -/
abbrev Γ7 : BoundCtx (Ty Unit) 7 :=
  (((((Δa.snoc N).snoc .unit).snoc R).snoc (.product N N)).snoc N).snoc N

/-- `test(k)`. -/
abbrev dTest {n : Nat} {Γ : BoundCtx (Ty Unit) n} {k : Tm Empty Sig n} (dk : Derivation Sig Γ₀ Γ k N) :
    Derivation Sig Γ₀ Γ (.op TSig.test k) (.coprod .unit .unit) :=
  .op (f := TSig.test) dk

abbrev dInner (m : Lv) {k : Tm Empty Sig 7} (dk : Derivation Sig Γ₀ Γ7 k N) :
    Derivation Sig Γ₀ Γ7 (inner m k) N :=
  .case (A := (Ty.unit : Ty Unit)) (B := Ty.unit) (dTest dk)
    (.let₁ (.op (f := s m) (.bv (ι := 1))) (.bv (ι := 0))) (.bv (ι := 2))

abbrev dtK (l m : Lv) {k : Tm Empty Sig 7} (dk : Derivation Sig Γ₀ Γ7 k N) :
    Derivation Sig Γ₀ Δa (tK l m k) N :=
  .let₁ (A := N) (.op (f := g) (.bv (ι := 0)))
    (.case (A := .unit) (B := .unit) (.op (f := TSig.test) (.bv (ι := 0)))
      (.let₁ (A := R) (.op (f := r l) (.bv (ι := 2)))
        (.case (A := .product N N) (B := .unit) (.bv (ι := 0))
          (.let₂ (A := N) (B := N) (.bv (ι := 0)) (dInner m dk)) (.bv (ι := 4))))
      (.bv (ι := 2)))

abbrev dt (l m : Lv) : Derivation Sig Γ₀ Δa (t l m) N := dtK l m (.op (f := g) (.bv (ι := 1)))

abbrev dtA (l m : Lv) : Derivation Sig Γ₀ Δa (tA l m) N := dtK l m (.op (f := g) (.bv (ι := 6)))

/-- The identity assignment of `a`. -/
abbrev σa : FAssign Sig Δa Δa := FAssign.ofAtomic PreTestBTreeNormExample.Δa_atom

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTestKTreeNormExample
