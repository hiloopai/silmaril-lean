module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.KTree.Ctx.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.KTree.NormExample.Defs

/-! # Two composite inputs: a pair and a sum

The signature of `PreTestKTreeReqExample`: a pure generator `g : () → ()`,
requests `r : () → (() × ()) + unit` and `s : () → ()`. The input context `Γ2`
has **two composite slots**: `p : () × ()` (older) and `x : () + unit`.

`t l m`:

  `let (a, b) = p in`
  `case x of`
  `  inl y => case test(g(b)) of`
  `      inl _ => let z = r_l(y) in case z of`
  `          inl q => let (y₁, w) = q in`
  `            case test(g(y₁)) of inl _ => (let v = s_m(w) in v) | inr _ => y₁`
  `        | inr _ => a`
  `    | inr _ => a`
  `| inr _ => a`

The generator test `test(g(b))` is on an **exposed component** of the pair
input, and the reply's component is tested **after the request**
(`test(g(y₁))`).

- `t2 l m` schedules the same computation differently: it cases on `x` first
  and unpacks `p` in each branch;
- `tW l m` returns the **wrong** component `b` in the `inr` branch of `x`.

The canonical leaves of `Γ2` are `cInl` (`p = (a, b)`, `x = inl y`) and `cInr`
(`p = (a, b)`, `x = inr ()`); `TInl` is the keyed tree expected at `cInl`.
-/

@[expose] public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTestKTreeCtxExample

open LocallyNameless (Derivation Tm)
open Reply (Γ₀)
open PreTest (KTree TSig FAssign CShape)
open PreGenExample (Lv N)
open PreTestShapeReplyExample (R)
open PreTestKTreeReqExample (Sig KT gOf)
open PreTestKTreeNormExample (g r s dTest)

set_option backward.isDefEq.respectTransparency false

/-- `p : () × ()`, `x : () + unit` (newest). -/
abbrev Γ2 : BoundCtx (Ty Unit) 2 := (BoundCtx.nil.snoc (.product N N)).snoc (.coprod N .unit)

/-! ## Terms -/

/-- `case test(g(y₁)) of inl _ => (let v = s_m(w) in v) | inr _ => y₁`, over a
context ending in `y₁, w` (`w` is `bv 0`). -/
abbrev inner (m : Lv) {n : Nat} : Tm Empty Sig (n + 2) :=
  .case (.op TSig.test (.op g (.bv 1))) (.let₁ (.op (s m) (.bv 1)) (.bv 0)) (.bv 2)

/-- `t`, with the result `e` of `x`'s `inr` branch (over `_, b, a, x, p`). -/
abbrev tK (l m : Lv) (e : Tm Empty Sig 5) : Tm Empty Sig 2 :=
  .let₂ (.bv 1)
    (.case (.bv 2)
      (.case (.op TSig.test (.op g (.bv 1)))
        (.let₁ (.op (r l) (.bv 1)) (.case (.bv 0) (.let₂ (.bv 0) (inner m)) (.bv 5)))
        (.bv 3))
      e)

abbrev t (l m : Lv) : Tm Empty Sig 2 := tK l m (.bv 2)

/-- The wrong component `b` in `x`'s `inr` branch. -/
abbrev tW (l m : Lv) : Tm Empty Sig 2 := tK l m (.bv 1)

/-- Case on `x` first, unpack `p` in each branch. -/
abbrev t2 (l m : Lv) : Tm Empty Sig 2 :=
  .case (.bv 0)
    (.let₂ (.bv 2)
      (.case (.op TSig.test (.op g (.bv 0)))
        (.let₁ (.op (r l) (.bv 3)) (.case (.bv 0) (.let₂ (.bv 0) (inner m)) (.bv 4)))
        (.bv 2)))
    (.let₂ (.bv 2) (.bv 1))

/-! ## Derivations -/

abbrev dInner (m : Lv) {n : Nat} {Γ : BoundCtx (Ty Unit) n} :
    Derivation Sig Γ₀ ((Γ.snoc N).snoc N) (inner m) N :=
  .case (A := (Ty.unit : Ty Unit)) (B := Ty.unit) (dTest (.op (f := g) (.bv (ι := 1))))
    (.let₁ (.op (f := s m) (.bv (ι := 1))) (.bv (ι := 0))) (.bv (ι := 2))

/-- `let z = r_l(y) in case z of inl q => let (y₁, w) = q in inner | inr _ => a`,
with `y` at `bv iy` and `a` at `bv (ia + 2)` inside the `inr` branch. -/
abbrev dReq (l m : Lv) {n : Nat} {Γ : BoundCtx (Ty Unit) n} (iy : Fin n) (hy : Γ.get iy = N)
    (ia : Fin (n + 2)) (ha : ((Γ.snoc R).snoc .unit).get ia = N) :
    Derivation Sig Γ₀ Γ (.let₁ (.op (r l) (.bv iy)) (.case (.bv 0) (.let₂ (.bv 0) (inner m))
      (.bv ia))) N :=
  .let₁ (A := R) (.op (f := r l) (varDerivation iy hy))
    (.case (A := .product N N) (B := .unit) (.bv (ι := 0))
      (.let₂ (A := N) (B := N) (.bv (ι := 0)) (dInner m)) (varDerivation ia ha))

abbrev dtK (l m : Lv) {e : Tm Empty Sig 5}
    (de : Derivation Sig Γ₀ ((((Γ2.snoc N).snoc N).snoc .unit)) e N) :
    Derivation Sig Γ₀ Γ2 (tK l m e) N :=
  .let₂ (A := N) (B := N) (.bv (ι := 1))
    (.case (A := N) (B := .unit) (.bv (ι := 2))
      (.case (A := (Ty.unit : Ty Unit)) (B := Ty.unit) (dTest (.op (f := g) (.bv (ι := 1))))
        (dReq l m 1 rfl 5 rfl) (.bv (ι := 3)))
      de)

abbrev dt (l m : Lv) : Derivation Sig Γ₀ Γ2 (t l m) N := dtK l m (.bv (ι := 2))

abbrev dtW (l m : Lv) : Derivation Sig Γ₀ Γ2 (tW l m) N := dtK l m (.bv (ι := 1))

abbrev dt2 (l m : Lv) : Derivation Sig Γ₀ Γ2 (t2 l m) N :=
  .case (A := N) (B := .unit) (.bv (ι := 0))
    (.let₂ (A := N) (B := N) (.bv (ι := 2))
      (.case (A := (Ty.unit : Ty Unit)) (B := Ty.unit) (dTest (.op (f := g) (.bv (ι := 0))))
        (dReq l m 3 rfl 4 rfl) (.bv (ι := 2))))
    (.let₂ (A := N) (B := N) (.bv (ι := 2)) (.bv (ι := 1)))

/-! ## The canonical leaves and the expected trees -/

/-- `p = (a, b)`, `x = inl y`: the atoms `b, a, y` (`y` newest). -/
abbrev cInl : CShape Γ2 := (((), .pair (.atom ()) (.atom ())), .inl (.atom ()))

/-- `p = (a, b)`, `x = inr ()`: the atoms `b, a` (`a` newest). -/
abbrev cInr : CShape Γ2 := (((), .pair (.atom ()) (.atom ())), .inr .unit)

abbrev Δ3 : BoundCtx (Ty Unit) 3 := ((BoundCtx.nil.snoc N).snoc N).snoc N
abbrev Δ5 : BoundCtx (Ty Unit) 5 := (Δ3.snoc N).snoc N
abbrev Δ2 : BoundCtx (Ty Unit) 2 := (BoundCtx.nil.snoc N).snoc N

/-- The slot `i`. -/
abbrev ret {n : Nat} {Γ : BoundCtx (Ty Unit) n} (i : Fin n) (h : Γ.get i = N) : KT Γ :=
  .leaf (varDerivation i h)

/-- `let v = s_m(w) in v` over `y₁, w, y, a, b`. -/
abbrev sW (m : Lv) : KT Δ5 :=
  .leaf (.let₁ (.op (f := s m) (Free.var (Φ := Sig) (pe := false) (Δ := Δ5) 1 () rfl).derivation)
    (varDerivation 0 rfl))

/-- The continuations of `r_l(y)`: on the pair reply `(y₁, w)` the keyed test of
`g(y₁)`; on unit, `a`. -/
def contC (pc : KT Δ5) (pu : KT Δ3) : (σ : Shape R) → KT (σ.extend Δ3).2
  | .inl (.pair (.atom _) (.atom _)) => pc
  | .inr .unit => pu

/-- After the pair reply: `case test(g(y₁)) of inl _ => s_m(w) | inr _ => y₁`. -/
abbrev TRep (m : Lv) : KT Δ5 := .test (gOf (.var 0 () rfl)) (sW m) (ret 0 rfl)

/-- The expected keyed tree at `cInl`, over `y, a, b`: the key `g(b)` on the
pair's exposed component, then the request on `y`. -/
abbrev TInl (l m : Lv) : KT Δ3 :=
  .test (gOf (.var 2 () rfl)) (.req true l (.var 0 () rfl) (contC (TRep m) (ret 1 rfl))) (ret 1 rfl)

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTestKTreeCtxExample
