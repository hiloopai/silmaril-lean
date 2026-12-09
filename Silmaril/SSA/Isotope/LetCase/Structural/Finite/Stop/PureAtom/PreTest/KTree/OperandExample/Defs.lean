module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.KTree.NormExample.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.KTree.CtxExample.Defs

/-! # Effectful operands: a request's result feeding a generator and a test

The signature of `PreTestKTreeReqExample`: a pure generator `g : () → ()`,
requests `s_m : () → ()` and `r_l : () → (() × ()) + unit` (a nested sum of a
product), one input `a`.

`t l m`, hand-written with **effectful operands**: the reply of `s_m(a)` is the
generator's argument, and the generator's result is tested, with nothing
let-bound; then the request `r_l(a)` is the scrutinee of a `case` on its mixed
reply:

  `case test(g(s_m(a))) of`
  `  inl _ => case r_l(a) of`
  `      inl q => let (y, w) = q in case test(g(y)) of inl _ => y | inr _ => w`
  `    | inr _ => a`
  `| inr _ => a`

- `u l m` is the explicit let-bound form:
  `let x = s_m(a) in let k = g(x) in case test(k) of inl _ => let z = r_l(a) in case z of … | inr _ => a`;
- `tE l m` makes an observable request **before** the first one:
  `let _ = s_m(a) in t l m`;
- `tS l m` swaps the nesting of the operand: `test(s_m(g(a)))` instead of
  `test(g(s_m(a)))`, so the request is made on `g(a)`;
- `tP m m'`, a pair of requests, `let (x, y) = (s_m(a), s_m'(a)) in x`, and
  `uP m m'`, its explicit let-bound form.

`TT`, `TE`, `TS`, `TPair` are the expected keyed trees.
-/

@[expose] public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTestKTreeOperandExample

open LocallyNameless (Derivation Tm)
open Reply (Γ₀)
open PreTest (KTree TSig FAssign)
open PreGenExample (Lv N)
open PreTestShapeReplyExample (R Δa)
open PreTestKTreeReqExample (Sig KT gOf va ga)
open PreTestKTreeNormExample (g r s dTest σa)
open PreTestKTreeCtxExample (ret)

set_option backward.isDefEq.respectTransparency false

/-! ## Terms -/

/-- After the pair reply: `case test(g(y)) of inl _ => y | inr _ => w`, over a
context ending in `y, w` (`w` is `bv 0`). -/
abbrev inner {n : Nat} : Tm Empty Sig (n + 2) := .case (.op TSig.test (.op g (.bv 1))) (.bv 2) (.bv 1)

/-- `t`, with the operand `e` of the first test. -/
abbrev tK (l : Lv) (e : Tm Empty Sig 1) : Tm Empty Sig 1 :=
  .case (.op TSig.test e)
    (.case (.op (r l) (.bv 1)) (.let₂ (.bv 0) inner) (.bv 2))
    (.bv 1)

/-- `test(g(s_m(a)))`. -/
abbrev t (l m : Lv) : Tm Empty Sig 1 := tK l (.op g (.op (s m) (.bv 0)))

/-- `test(s_m(g(a)))`: the operand's nesting swapped. -/
abbrev tS (l m : Lv) : Tm Empty Sig 1 := tK l (.op (s m) (.op g (.bv 0)))

/-- An observable request before the first one. -/
abbrev tE (l m : Lv) : Tm Empty Sig 1 := .let₁ (.op (s m) (.bv 0)) (Tm.lift (t l m))

/-- The explicit let-bound form of `t`. -/
abbrev u (l m : Lv) : Tm Empty Sig 1 :=
  .let₁ (.op (s m) (.bv 0))
    (.let₁ (.op g (.bv 0))
      (.case (.op TSig.test (.bv 0))
        (.let₁ (.op (r l) (.bv 3)) (.case (.bv 0) (.let₂ (.bv 0) inner) (.bv 5)))
        (.bv 3)))

/-- A pair of requests, unpacked. -/
abbrev tP (m m' : Lv) : Tm Empty Sig 1 := .let₂ (.pair (.op (s m) (.bv 0)) (.op (s m') (.bv 0))) (.bv 1)

/-- Its explicit let-bound form. -/
abbrev uP (m m' : Lv) : Tm Empty Sig 1 := .let₁ (.op (s m) (.bv 0)) (.let₁ (.op (s m') (.bv 1)) (.bv 1))

/-! ## Derivations -/

abbrev dInner {n : Nat} {Γ : BoundCtx (Ty Unit) n} : Derivation Sig Γ₀ ((Γ.snoc N).snoc N) inner N :=
  .case (A := (Ty.unit : Ty Unit)) (B := Ty.unit) (dTest (.op (f := g) (.bv (ι := 1))))
    (.bv (ι := 2)) (.bv (ι := 1))

abbrev dtK (l : Lv) {e : Tm Empty Sig 1} (de : Derivation Sig Γ₀ Δa e N) :
    Derivation Sig Γ₀ Δa (tK l e) N :=
  .case (A := (Ty.unit : Ty Unit)) (B := Ty.unit) (dTest de)
    (.case (A := .product N N) (B := .unit) (.op (f := r l) (.bv (ι := 1)))
      (.let₂ (A := N) (B := N) (.bv (ι := 0)) dInner) (.bv (ι := 2)))
    (.bv (ι := 1))

abbrev dt (l m : Lv) : Derivation Sig Γ₀ Δa (t l m) N :=
  dtK l (.op (f := g) (.op (f := s m) (.bv (ι := 0))))

abbrev dtS (l m : Lv) : Derivation Sig Γ₀ Δa (tS l m) N :=
  dtK l (.op (f := s m) (.op (f := g) (.bv (ι := 0))))

abbrev dtE (l m : Lv) : Derivation Sig Γ₀ Δa (tE l m) N :=
  .let₁ (.op (f := s m) (.bv (ι := 0))) ((dt l m).lift (B := N))

abbrev du (l m : Lv) : Derivation Sig Γ₀ Δa (u l m) N :=
  .let₁ (A := N) (.op (f := s m) (.bv (ι := 0)))
    (.let₁ (A := N) (.op (f := g) (.bv (ι := 0)))
      (.case (A := (Ty.unit : Ty Unit)) (B := Ty.unit) (dTest (.bv (ι := 0)))
        (.let₁ (A := R) (.op (f := r l) (.bv (ι := 3)))
          (.case (A := .product N N) (B := .unit) (.bv (ι := 0))
            (.let₂ (A := N) (B := N) (.bv (ι := 0)) dInner) (.bv (ι := 5))))
        (.bv (ι := 3))))

abbrev dtP (m m' : Lv) : Derivation Sig Γ₀ Δa (tP m m') N :=
  .let₂ (A := N) (B := N) (.pair (.op (f := s m) (.bv (ι := 0))) (.op (f := s m') (.bv (ι := 0))))
    (.bv (ι := 1))

abbrev duP (m m' : Lv) : Derivation Sig Γ₀ Δa (uP m m') N :=
  .let₁ (A := N) (.op (f := s m) (.bv (ι := 0)))
    (.let₁ (A := N) (.op (f := s m') (.bv (ι := 1))) (.bv (ι := 1)))

/-! ## The expected keyed trees -/

/-- The continuation of an atom reply. -/
def atomK {n : Nat} {Γ : BoundCtx (Ty Unit) n} (T : KT (Γ.snoc N)) : (σ : Shape N) → KT (σ.extend Γ).2
  | .atom _ => T

/-- The continuations of `r_l`: `pc` on the pair reply, `pu` on unit. -/
def contR {n : Nat} {Γ : BoundCtx (Ty Unit) n} (pc : KT ((Γ.snoc N).snoc N)) (pu : KT Γ) :
    (σ : Shape R) → KT (σ.extend Γ).2
  | .inl (.pair (.atom _) (.atom _)) => pc
  | .inr .unit => pu

/-- After the pair reply `(y, w)`: the key `g(y)`. -/
abbrev TRep {n : Nat} {Γ : BoundCtx (Ty Unit) n} : KT ((Γ.snoc N).snoc N) :=
  .test (gOf (.var 0 () rfl)) (ret 0 rfl) (ret 1 rfl)

/-- After the first reply `x` (at slot `ix`), with `a` at slot `ia`: the key
`g(x)`, then `r_l(a)` with the pair continuation `TRep` and `a` on unit. -/
abbrev TX (l : Lv) {n : Nat} {Γ : BoundCtx (Ty Unit) n} (ix ia : Fin n) (hx : Γ.get ix = N)
    (ha : Γ.get ia = N) : KT Γ :=
  .test (gOf (.var ix () hx)) (.req true l (.var ia () ha) (contR TRep (ret ia ha))) (ret ia ha)

/-- `t`: `s_m(a)`, then the key `g(x)` on its reply, then `r_l(a)`. -/
abbrev TT (l m : Lv) : KT Δa := .req false m va (atomK (TX l (Γ := Δa.snoc N) 0 1 rfl rfl))

/-- `tE`: `s_m(a)` twice before the rest. -/
abbrev TE (l m : Lv) : KT Δa :=
  .req false m va (atomK (.req false m (.var 1 () rfl)
    (atomK (TX l (Γ := (Δa.snoc N).snoc N) 0 2 rfl rfl))))

/-- `tS`: the request on `g(a)`, then the key `x` itself. -/
abbrev TS (l m : Lv) : KT Δa :=
  .req false m ga (atomK (.test (.var 0 () rfl)
    (.req true l (.var 1 () rfl) (contR TRep (ret 1 rfl))) (ret 1 rfl)))

/-- `tP`: `s_m(a)`, then `s_m'(a)`, then the first reply. -/
abbrev TPair (m m' : Lv) : KT Δa :=
  .req false m va (atomK (.req false m' (.var 1 () rfl) (atomK (ret 1 rfl))))

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTestKTreeOperandExample
