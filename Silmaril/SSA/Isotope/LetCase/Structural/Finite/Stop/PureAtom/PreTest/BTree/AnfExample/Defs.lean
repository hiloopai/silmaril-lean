module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.BTree.NormExample.Defs

/-! # Mixed computations in bound positions and scrutinees

The signature of `PreTestShapeReplyExample`: requests `r : () → (() × ()) + unit`
and `s : () → ()`, one input `a`.

`t2 m`, with a **test computation bound by `let`** whose branches yield a value
or a request's reply, and a test of the bound result:
  `let z = (case test(a) of inl _ => a | inr _ => s_m(a)) in`
  `case test(z) of inl _ => (let w = s_m(z) in w) | inr _ => z`

`u2 m`, hand-written A-normal syntax for it:
  `case test(a) of`
  `  inl _ => (case test(a) of inl _ => (let w = s_m(a) in w) | inr _ => a)`
  `| inr _ => let z = s_m(a) in case test(z) of inl _ => (let w = s_m(z) in w) | inr _ => z`

`u2bad m` **reschedules** the second request before the test of `z` in the
reachable `inr` branch:
  `… | inr _ => let z = s_m(a) in let w = s_m(z) in case test(z) of inl _ => w | inr _ => z`

`t3 l m`, a **request as a `case` scrutinee**:
  `case r_l(a) of inl p => (let (y, w) = p in let q = s_m(w) in q) | inr _ => a`

`T2 m` and `U2bad m` are the `BTree`s that the normal forms are checked
against (as terms).
-/

@[expose] public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTestBTreeAnfExample

open LocallyNameless (Derivation Tm)
open Reply (Γ₀)
open PreTest (BTree TSig)
open PreGenExample (Lv N)
open PreTestShapeReplyExample (R rtrg Sig Δa Γp r s va)
open PreTestBTreeExample (BT ret retW)
open PreTestBTreeOpaqueExample (sa)
open PreTestBTreeNormExample (sW dsW)

/-! ## Terms -/

abbrev t2 (m : Lv) : Tm Empty Sig 1 :=
  .let₁ (.case (.op TSig.test (.bv 0)) (.bv 1) (.op (s m) (.bv 1)))
    (.case (.op TSig.test (.bv 0)) (sW m 1) (.bv 1))

abbrev u2 (m : Lv) : Tm Empty Sig 1 :=
  .case (.op TSig.test (.bv 0)) (.case (.op TSig.test (.bv 1)) (sW m 2) (.bv 2))
    (.let₁ (.op (s m) (.bv 1)) (.case (.op TSig.test (.bv 0)) (sW m 1) (.bv 1)))

abbrev u2bad (m : Lv) : Tm Empty Sig 1 :=
  .case (.op TSig.test (.bv 0)) (.case (.op TSig.test (.bv 1)) (sW m 2) (.bv 2))
    (.let₁ (.op (s m) (.bv 1)) (.let₁ (.op (s m) (.bv 0)) (.case (.op TSig.test (.bv 1)) (.bv 1) (.bv 2))))

abbrev t3 (l m : Lv) : Tm Empty Sig 1 :=
  .case (.op (r l) (.bv 0)) (.let₂ (.bv 0) (sW m 0)) (.bv 1)

/-! ## Derivations -/

abbrev Γz : BoundCtx (Ty Unit) 2 := Δa.snoc N

/-- `case test(z) of inl _ => (let w = s_m(z) in w) | inr _ => z`, with `z` newest. -/
abbrev dKz (m : Lv) {n : Nat} {Γ : BoundCtx (Ty Unit) n} :
    Derivation Sig Γ₀ (Γ.snoc N) (.case (.op TSig.test (.bv 0)) (sW m 1) (.bv 1)) N :=
  .case (A := .unit) (B := .unit) (.op (f := TSig.test) (varDerivation (Δ := Γ.snoc N) 0 rfl))
    (dsW m 1 rfl) (varDerivation 1 rfl)

abbrev dt2 (m : Lv) : Derivation Sig Γ₀ Δa (t2 m) N :=
  .let₁ (A := N) (.case (A := .unit) (B := .unit)
      (.op (f := TSig.test) (varDerivation (Δ := Δa) 0 rfl)) (varDerivation 1 rfl)
      (.op (f := s m) (varDerivation 1 rfl)))
    (dKz m (Γ := Δa))

abbrev du2 (m : Lv) : Derivation Sig Γ₀ Δa (u2 m) N :=
  .case (A := .unit) (B := .unit) (.op (f := TSig.test) (varDerivation (Δ := Δa) 0 rfl))
    (.case (A := .unit) (B := .unit)
      (.op (f := TSig.test) (varDerivation (Δ := Δa.snoc .unit) 1 rfl))
      (dsW m 2 rfl) (varDerivation 2 rfl))
    (.let₁ (A := N) (.op (f := s m) (varDerivation 1 rfl)) (dKz m (Γ := Δa.snoc .unit)))

abbrev du2bad (m : Lv) : Derivation Sig Γ₀ Δa (u2bad m) N :=
  .case (A := .unit) (B := .unit) (.op (f := TSig.test) (varDerivation (Δ := Δa) 0 rfl))
    (.case (A := .unit) (B := .unit)
      (.op (f := TSig.test) (varDerivation (Δ := Δa.snoc .unit) 1 rfl))
      (dsW m 2 rfl) (varDerivation 2 rfl))
    (.let₁ (A := N) (.op (f := s m) (varDerivation 1 rfl))
      (.let₁ (A := N) (.op (f := s m) (varDerivation 0 rfl))
        (.case (A := .unit) (B := .unit)
          (.op (f := TSig.test) (varDerivation (Δ := ((Δa.snoc .unit).snoc N).snoc N) 1 rfl))
          (varDerivation 1 rfl) (varDerivation 2 rfl))))

abbrev dt3 (l m : Lv) : Derivation Sig Γ₀ Δa (t3 l m) N :=
  .case (A := .product N N) (B := .unit) (.op (f := r l) (varDerivation 0 rfl))
    (.let₂ (A := N) (B := N) (.bv (ι := 0)) (dsW m 0 rfl)) (varDerivation 1 rfl)

/-! ## The trees -/

/-- The continuation of an atom reply. -/
def atomCont {n : Nat} {Γ : BoundCtx (Ty Unit) n} (T : BT (Γ.snoc N)) :
    (σ : Shape N) → BT (σ.extend Γ).2
  | .atom _ => T

/-- `case test(z) of inl _ => (let w = s_m(z) in w) | inr _ => z`, over `a, z`. -/
abbrev Kz (m : Lv) : BT Γz := .test 0 rfl (.req false m (.var 0 () rfl) retW) (ret 0 rfl)

abbrev T2 (m : Lv) : BT Δa :=
  .test 0 rfl (.test 0 rfl (sa m) (ret 0 rfl)) (.req false m va (atomCont (Kz m)))

/-- After `z` and `w`: `case test(z) of inl _ => w | inr _ => z`. -/
abbrev Kw : BT (Γz.snoc N) := .test 1 rfl (ret 0 rfl) (ret 1 rfl)

abbrev U2bad (m : Lv) : BT Δa :=
  .test 0 rfl (.test 0 rfl (sa m) (ret 0 rfl))
    (.req false m va (atomCont (.req false m (.var 0 () rfl) (atomCont Kw))))

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTestBTreeAnfExample
