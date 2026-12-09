module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.BTree.Norm.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.BTree.OpaqueExample.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.BTree.CtxExample.Defs

/-! # Hand-written mixed terms, normalized

The signature of `PreTestShapeReplyExample`: requests `r : () → (() × ()) + unit`
and `s : () → ()`, one input `a`. The terms are written as plain LetCase syntax;
no tree is supplied.

`t1 l m`:
  `let z = a in case test(z) of`
  `  inl _ => R | inr _ => R`, where
  `R = let x = r_l(z) in case x of`
  `      inl p => let (y, w) = p in let c = z in`
  `                case test(c) of inl _ => (let q = s_m(w) in q) | inr _ => (let q = s_m(w) in q)`
  `    | inr _ => z`

It tests the alias `z` of `a`, makes a request on it, unpacks the nested reply,
and re-tests `a` through a second alias `c`.

`u1 l m`: `let c = a in let x = r_l(c) in case x of inl p => let (y, w) = p in
let q = s_m(w) in q | inr _ => c` (test-free). `u1Y` requests `s` on `y`
instead of `w` (a changed operand); `u1U` makes a request `s_m(c)` in the unit
branch (a different reachable branch).

**A composite input** `a : (), x : (() × ()) + unit` (`Γx`). Against the
hand-written `body m eA` of `PreTestShapeReplyExample` (unpack `x`, test the
component `y`), `uX m` is
  `let c = x in case c of inl p => let (y, z) = p in`
  `  case test(y) of inl _ => (case test(y) of inl _ => (let w = s_m(z) in w) | inr _ => z)`
  `                | inr _ => y`
  `| inr _ => a`:
a pure alias of the composite input, then a re-test of the component `y`.
`uXY` requests `s` on `y` (a changed component); `uXU` makes a request `s_m(a)`
in the unit case (a changed reachable request).
-/

@[expose] public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTestBTreeNormExample

open LocallyNameless (Derivation Tm)
open Reply (Γ₀)
open PreTest (BTree TSig)
open PreGenExample (Lv N)
open PreTestShapeReplyExample (R rtrg Sig Δa Γp r s)

/-- `let q = s_m(w) in q`, with `w` in slot `k`. -/
abbrev sW (m : Lv) {n : Nat} (k : Fin n) : Tm Empty Sig n := .let₁ (.op (s m) (.bv k)) (.bv 0)

/-- Slots `w, y, p, x, u, z, a`: `let c = z in case test(c) of _ => s_m(w) | _ => s_m(w)`. -/
abbrev body1 (m : Lv) : Tm Empty Sig 7 :=
  .let₁ (.bv 5) (.case (.op TSig.test (.bv 0)) (sW m 2) (sW m 2))

/-- Slots `u, z, a`. -/
abbrev R1 (l m : Lv) : Tm Empty Sig 3 :=
  .let₁ (.op (r l) (.bv 1)) (.case (.bv 0) (.let₂ (.bv 0) (body1 m)) (.bv 3))

abbrev t1 (l m : Lv) : Tm Empty Sig 1 :=
  .let₁ (.bv 0) (.case (.op TSig.test (.bv 0)) (R1 l m) (R1 l m))

/-- `let c = a in let x = r_l(c) in case x of inl p => let (y, w) = p in k | inr _ => e`. -/
abbrev uOf (l : Lv) (k : Tm Empty Sig 6) (e : Tm Empty Sig 4) : Tm Empty Sig 1 :=
  .let₁ (.bv 0) (.let₁ (.op (r l) (.bv 0)) (.case (.bv 0) (.let₂ (.bv 0) k) e))

abbrev u1 (l m : Lv) : Tm Empty Sig 1 := uOf l (sW m 0) (.bv 2)
abbrev u1Y (l m : Lv) : Tm Empty Sig 1 := uOf l (sW m 1) (.bv 2)
abbrev u1U (l m : Lv) : Tm Empty Sig 1 := uOf l (sW m 0) (sW m 2)

/-- `a` is an atom slot. -/
theorem Δa_atom : Atomic Δa := fun i => ⟨(), by fin_cases i; rfl⟩

/-- The identity assignment of `a`. -/
abbrev σa : Assignment Δa Δa := PreTest.atomAssign Δa_atom

/-! ## Derivations -/

abbrev dsW (m : Lv) {n : Nat} {Γ : BoundCtx (Ty Unit) n} (k : Fin n) (hk : Γ.get k = N) :
    Derivation Sig Γ₀ Γ (sW m k) N :=
  .let₁ (.op (f := s m) (varDerivation k hk)) (.bv (ι := 0))

abbrev Γ3 : BoundCtx (Ty Unit) 3 := (Δa.snoc N).snoc .unit
abbrev Γ7 : BoundCtx (Ty Unit) 7 := ((((Γ3.snoc R).snoc (.product N N)).snoc N).snoc N)

abbrev dbody1 (m : Lv) : Derivation Sig Γ₀ Γ7 (body1 m) N :=
  .let₁ (A := N) (.bv (ι := 5)) (.case (A := .unit) (B := .unit)
    (.op (f := TSig.test) (varDerivation (Δ := Γ7.snoc N) 0 rfl))
    (dsW m 2 rfl) (dsW m 2 rfl))

abbrev dR1 (l m : Lv) : Derivation Sig Γ₀ Γ3 (R1 l m) N :=
  .let₁ (A := R) (.op (f := r l) (varDerivation 1 rfl)) (.case (A := .product N N) (B := .unit)
    (varDerivation (Δ := Γ3.snoc R) 0 rfl) (.let₂ (A := N) (B := N) (.bv (ι := 0)) (dbody1 m))
    (varDerivation 3 rfl))

abbrev dt1 (l m : Lv) : Derivation Sig Γ₀ Δa (t1 l m) N :=
  .let₁ (A := N) (.bv (ι := 0)) (.case (A := .unit) (B := .unit)
    (.op (f := TSig.test) (varDerivation (Δ := Δa.snoc N) 0 rfl)) (dR1 l m) (dR1 l m))

abbrev duOf (l : Lv) {k : Tm Empty Sig 6} {e : Tm Empty Sig 4}
    (dk : Derivation Sig Γ₀ (((((Δa.snoc N).snoc R).snoc (.product N N)).snoc N).snoc N) k N)
    (de : Derivation Sig Γ₀ (((Δa.snoc N).snoc R).snoc .unit) e N) :
    Derivation Sig Γ₀ Δa (uOf l k e) N :=
  .let₁ (A := N) (.bv (ι := 0)) (.let₁ (A := R) (.op (f := r l) (varDerivation 0 rfl))
    (.case (A := .product N N) (B := .unit) (varDerivation (Δ := (Δa.snoc N).snoc R) 0 rfl)
      (.let₂ (A := N) (B := N) (.bv (ι := 0)) dk) de))

abbrev du1 (l m : Lv) : Derivation Sig Γ₀ Δa (u1 l m) N := duOf l (dsW m 0 rfl) (varDerivation 2 rfl)
abbrev du1Y (l m : Lv) : Derivation Sig Γ₀ Δa (u1Y l m) N :=
  duOf l (dsW m 1 rfl) (varDerivation 2 rfl)
abbrev du1U (l m : Lv) : Derivation Sig Γ₀ Δa (u1U l m) N := duOf l (dsW m 0 rfl) (dsW m 2 rfl)

/-! ## A composite input -/

open PreTestBTreeCtxExample (Γx zz)
open PreTestBTreeExample (BT yy)
open PreTestBTreeOpaqueExample (sy)

/-- `case test(y) of inl _ => (case test(y) of inl _ => (let w = s_m(y) in w) | inr _ => z)
| inr _ => y`, over the pair slots. -/
abbrev pcRY (m : Lv) : BT Γp := .test 0 rfl (.test 0 rfl (sy m) zz) yy

/-- Slots `z, y, p, c, x, a`: test `y`, then re-test it. -/
abbrev kR (inner : Tm Empty Sig 8) : Tm Empty Sig 6 :=
  .case (.op TSig.test (.bv 1)) (.case (.op TSig.test (.bv 2)) inner (.bv 2)) (.bv 2)

/-- `let c = x in case c of inl p => let (y, z) = p in k | inr _ => e`. -/
abbrev uX0 (k : Tm Empty Sig 6) (e : Tm Empty Sig 4) : Tm Empty Sig 2 :=
  .let₁ (.bv 0) (.case (.bv 0) (.let₂ (.bv 0) k) e)

abbrev uX (m : Lv) : Tm Empty Sig 2 := uX0 (kR (sW m 2)) (.bv 3)
abbrev uXY (m : Lv) : Tm Empty Sig 2 := uX0 (kR (sW m 3)) (.bv 3)
abbrev uXU (m : Lv) : Tm Empty Sig 2 := uX0 (kR (sW m 2)) (sW m 3)

abbrev Γ6 : BoundCtx (Ty Unit) 6 := (((Γx.snoc R).snoc (.product N N)).snoc N).snoc N
abbrev Γ8 : BoundCtx (Ty Unit) 8 := (Γ6.snoc .unit).snoc .unit

abbrev dkR {inner : Tm Empty Sig 8} (di : Derivation Sig Γ₀ Γ8 inner N) :
    Derivation Sig Γ₀ Γ6 (kR inner) N :=
  .case (A := .unit) (B := .unit) (.op (f := TSig.test) (varDerivation (Δ := Γ6) 1 rfl))
    (.case (A := .unit) (B := .unit)
      (.op (f := TSig.test) (varDerivation (Δ := Γ6.snoc .unit) 2 rfl)) di
      (varDerivation 2 rfl))
    (varDerivation 2 rfl)

abbrev duX0 {k : Tm Empty Sig 6} {e : Tm Empty Sig 4} (dk : Derivation Sig Γ₀ Γ6 k N)
    (de : Derivation Sig Γ₀ ((Γx.snoc R).snoc .unit) e N) : Derivation Sig Γ₀ Γx (uX0 k e) N :=
  .let₁ (A := R) (varDerivation 0 rfl) (.case (A := .product N N) (B := .unit)
    (varDerivation (Δ := Γx.snoc R) 0 rfl) (.let₂ (A := N) (B := N) (.bv (ι := 0)) dk) de)

abbrev duX (m : Lv) : Derivation Sig Γ₀ Γx (uX m) N := duX0 (dkR (dsW m 2 rfl)) (varDerivation 3 rfl)
abbrev duXY (m : Lv) : Derivation Sig Γ₀ Γx (uXY m) N :=
  duX0 (dkR (dsW m 3 rfl)) (varDerivation 3 rfl)
abbrev duXU (m : Lv) : Derivation Sig Γ₀ Γx (uXU m) N := duX0 (dkR (dsW m 2 rfl)) (dsW m 3 rfl)

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTestBTreeNormExample
