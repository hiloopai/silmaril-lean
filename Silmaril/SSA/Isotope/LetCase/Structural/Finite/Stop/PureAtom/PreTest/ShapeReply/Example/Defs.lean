module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.Shape.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreGen.Example.Defs

/-! # A nested reply: `(atom × atom) + unit`

The pure test `test : () → unit + unit`, requests `r lo ≤ r hi : () → (() × ()) + unit`
with a **nested** reply, and requests `s lo ≤ s hi : () → ()`; one input atom `a`.

The reply type `R = (() × ()) + unit` has two shapes: `inl (y, z)`, which adds
two atom slots, and `inr ()`, which adds **none**. The generic request
`top l m` is `let x = r_l(a) in body m` with

  `body m = case x of inl p => (let (y, z) = p in M) | inr _ => a`,
  `M = case test(y) of inl _ => (let w = s_m(z) in w) | inr _ => y`;

its per-shape continuations are the request/test trees `pairTree m` (over the
fresh slots `y, z`: a test of the reply atom `y`, then a request `s` on `z`
or a return of `y`) and `unitTree` (return `a`, with no request). So the two
reply shapes follow different effect schedules.

`topU l m` changes the reachable unit branch: it requests `s_m(a)` before
returning `a`.
-/

@[expose] public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTestShapeReplyExample

open LocallyNameless (Derivation Tm)
open Reply (Γ₀)
open PreTest (Skel GTree TSig)
open PreGenExample (Lv N)

/-- The nested reply type `(() × ()) + unit`. -/
abbrev R : Ty Unit := .coprod (.product N N) .unit

/-- `r` (key `true`) replies `R`; `s` (key `false`) replies `()`. -/
abbrev rtrg (k : Bool) : Ty Unit := bif k then R else N

abbrev Sig := TSig Empty (fun e => e.elim) (fun e => e.elim) Bool (fun _ => Lv) (fun _ => N) rtrg ()

abbrev r (l : Lv) : Sig := TSig.eprim true l
abbrev s (m : Lv) : Sig := TSig.eprim false m

abbrev SK {n : Nat} (Γ : BoundCtx (Ty Unit) n) : Type :=
  Skel Empty (fun e => e.elim) (fun e => e.elim) Bool (fun _ => Lv) (fun _ => N) rtrg () Γ N

abbrev GT {n : Nat} (Γ : BoundCtx (Ty Unit) n) : Type :=
  GTree Empty (fun e => e.elim) (fun e => e.elim) Bool (fun _ => Lv) (fun _ => N) rtrg () Γ N

/-- The input `a`. -/
abbrev Δa : BoundCtx (Ty Unit) 1 := BoundCtx.nil.snoc N

/-- The fresh slots of the pair shape: `y` is `bv 0`, `z` is `bv 1`, `a` is `bv 2`. -/
abbrev Γp : BoundCtx (Ty Unit) 3 := (Δa.snoc N).snoc N

/-- The pair shape `inl (y, z)` and the unit shape `inr ()`. -/
abbrev shp : Shape R := .inl (.pair (.atom ()) (.atom ()))
abbrev shu : Shape R := .inr .unit

abbrev va : Free Sig false Δa N := .var 0 () rfl
abbrev vz : Free Sig false Γp N := .var 1 () rfl

/-- The leaf returning slot `i`. -/
def ret {n : Nat} {Γ : BoundCtx (Ty Unit) n} (i : Fin n) (hi : Γ.get i = N) : SK Γ :=
  .leaf (varDerivation i hi) (varDerivation i hi) trivial trivial

/-- `case test(y) of inl _ => (let w = s_m(z) in w) | inr _ => y`. -/
abbrev pairTree (m : Lv) : SK Γp := .test 0 rfl (.req false m m vz () rfl (ret 0 rfl)) (ret 0 rfl)

/-- `a`, with no request. -/
abbrev unitTree : SK Δa := ret 0 rfl

/-- `let w = s_m(a) in w`. -/
abbrev unitReq (m : Lv) : SK Δa := .req false m m va () rfl (ret 0 rfl)

/-- `M`, over any context ending in `y, z` (`z` is `bv 0`, `y` is `bv 1`); it
mentions only `y` and `z`, so it is the same term at every depth. -/
abbrev Mp (m : Lv) (k : Nat) : Tm Empty Sig (k + 2) :=
  .case (.op TSig.test (.bv 1)) (.let₁ (.op (s m) (.bv 1)) (.bv 0)) (.bv 2)

/-- The body: `case x of inl p => (let (y, z) = p in M) | inr _ => e`, where the
unit branch `e` is `a` (`bv 2`) or `let w = s_m(a) in w`. -/
abbrev body (m : Lv) (e : Tm Empty Sig 3) : Tm Empty Sig 2 :=
  .case (.bv 0) (.let₂ (.bv 0) (Mp m 3)) e

abbrev eA : Tm Empty Sig 3 := .bv 2
abbrev eS (m : Lv) : Tm Empty Sig 3 := .let₁ (.op (s m) (.bv 2)) (.bv 0)

/-- The context of `M`: `a, x, p, y, z`. -/
abbrev Δ5 : BoundCtx (Ty Unit) 5 := (((Δa.snoc R).snoc (.product N N)).snoc N).snoc N

/-- The operand `z` of `s` inside `M` (under the test's unit binder). -/
abbrev vM : Free Sig false (Δ5.snoc .unit) N := .var 1 () rfl

abbrev dMp (m : Lv) : Derivation Sig Γ₀ Δ5 (Mp m 3) N :=
  .case (A := .unit) (B := .unit) (.op (f := (TSig.test : Sig)) (.bv (ι := 1)))
    (.let₁ (.op (f := s m) vM.derivation) (.bv (ι := 0))) (.bv (ι := 2))

abbrev dBody (m : Lv) {e : Tm Empty Sig 3} (de : Derivation Sig Γ₀ ((Δa.snoc R).snoc .unit) e N) :
    Derivation Sig Γ₀ (Δa.snoc R) (body m e) N :=
  .case (A := .product N N) (B := .unit) (.bv (ι := 0))
    (.let₂ (A := N) (B := N) (.bv (ι := 0)) (dMp m)) de

abbrev dA : Derivation Sig Γ₀ ((Δa.snoc R).snoc .unit) eA N := .bv (ι := 2)

/-- The operand `a` of `s` in the changed unit branch. -/
abbrev vU : Free Sig false ((Δa.snoc R).snoc .unit) N := .var 2 () rfl

abbrev dS (m : Lv) : Derivation Sig Γ₀ ((Δa.snoc R).snoc .unit) (eS m) N :=
  .let₁ (.op (f := s m) vU.derivation) (.bv (ι := 0))

/-- The per-shape continuations: the pair shape continues with `pairTree m`, the
unit shape with `u`. -/
def next (m : Lv) (u : SK Δa) : (σ : Shape R) → GT (σ.extend Δa).2
  | .inl (.pair (.atom _) (.atom _)) => .skel (pairTree m)
  | .inr .unit => .skel u

/-- `let x = r_l(a) in case x of inl p => (let (y, z) = p in M) | inr _ => a`. -/
abbrev top (l m : Lv) : GT Δa := .req true l va (dBody m dA) (next m unitTree)

/-- The changed unit branch: `… | inr _ => (let w = s_m(a) in w)`. -/
abbrev topU (l m : Lv) : GT Δa := .req true l va (dBody m (dS m)) (next m (unitReq m))

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTestShapeReplyExample
