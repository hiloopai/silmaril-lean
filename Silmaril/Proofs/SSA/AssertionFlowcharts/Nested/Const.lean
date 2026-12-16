module

public import Silmaril.Proofs.SSA.AssertionFlowcharts.Nested.Subst
public import Silmaril.Proofs.SSA.AssertionFlowcharts.Nested.Typing
public import Silmaril.Proofs.SSA.AssertionFlowcharts.PureLoop.Equations

public section

namespace Silmaril.SSA.AssertionFlowcharts.Nested.Proofs

open _root_.SSA Ref Nom
open AssertionCompleteness (realize ControlEq)
open PureLoop (Control)
open Partial (Leaf)

variable {N W : Type} [DecidableEq N] [Infinite N] [NomSepAlg N W]
    {S : Sig} {I : Model N S W} {Γ Δ : Ctx S} {l k j : S.LTy} {p : S.CTy} {A B : S.Ty}
    {sg : Specs I} {e : EffAlg I}

abbrev spin : RTm I Γ l .reg := .app (.fix .stoup (.snd .stoup)) .unit

theorem spin_bot (γ : I.env Γ) : (spin (l := l)).den γ = ⊥ := by
  change Tree.bind (Tree.dagger (fun x : PUnit => Tree.ret (.inr x : I.lab l ⊕ PUnit)) .unit)
    Tree.ret = _
  rw [Tree.bind_ret]
  by_contra h
  obtain ⟨z, _, stop, _⟩ := Tree.dagger_ne_bot h
  exact stop z rfl

/-- Ignore the exit and its argument, at every leaf of a label record. -/
@[expose] def const (r : RTm I Γ l .reg) : (k : S.LTy) → RTm I Γ l (.lab k)
  | .top => .top
  | .arr _ => .lam r.wk
  | .prod a b => .pair (const r a) (const r b)

theorem pure_const {r : RTm I Γ l .reg} (h : Pure r) (k : S.LTy) : Pure (const r k) := by
  induction k with
  | top => trivial
  | arr => exact pure_wk h
  | prod _ _ a b => exact ⟨a, b⟩

theorem const_wk {r : RTm I Γ l .reg} (hr : Pure r) (k : S.LTy) :
    (const r k).wk (A := A) = const r.wk k := by
  induction k with
  | top => rfl
  | arr => exact congrArg RTm.lam (wk_lift hr _)
  | prod _ _ a b => exact congrArg₂ RTm.pair a b

theorem const_den (r : RTm I Γ l .reg) (γ : I.env Γ) (x : I.lab k) :
    (const r k).den γ x = r.den γ := by
  induction k with
  | top => exact x.elim
  | arr => exact r.den_wk γ x
  | prod _ _ a b => cases x <;> [exact a _; exact b _]

abbrev RegEq (sg : Specs I) (e : EffAlg I) (r s : RTm I Γ l .reg) (P : Assn I Γ) :=
  Control sg e (free I Γ l) r s P

abbrev LabEq (sg : Specs I) (e : EffAlg I) (t u : RTm I Γ l (.lab k)) (M : LTyR I Γ k) :=
  Partial.Proofs.LabControl sg e (free I Γ l) t u M

variable {t u v : RTm I Γ l (.lab k)} {M : LTyR I Γ k} {r s : RTm I Γ l .reg} {P : Assn I Γ}

theorem lab_chain (a : LabEq sg e t u M) (b : LabEq sg e u v M) : LabEq sg e t v M :=
  ⟨_, a.choose_spec.transLab b.choose_spec⟩

theorem lab_rev (a : LabEq sg e t u M) : LabEq sg e u t M := ⟨_, a.choose_spec.symmLab⟩

theorem arg_eq {t u : RTm I Γ l (.lab (.arr A))} {Q : Assn I (A :: Γ)}
    (h : LabEq sg e t u (.arr A Q .one)) (x : Tm S .pure Γ A) (hp : P.Entails (Q.subst x)) :
    RegEq sg e (.app t x) (.app u x) P :=
  PureLoop.Proofs.apply_eq h x hp

variable (E : PureEffects e)
include E

theorem lab (h : Pure t) (hM : One M) : Der sg e (.lab .part (free I Γ l) t M) :=
  typed_lab E h (one_set _) hM (fun γ _ w _ y _ => any γ y w)

theorem reg (h : Pure r) (P : Assn I Γ) : Der sg e (.reg .part (free I Γ l) r P e.one) :=
  typed_reg E h (one_set _) (fun γ w _ y _ => any γ y w)

theorem lab_refl (ht : Pure t) (hm : One M) : LabEq sg e t t M :=
  ⟨_, .reflLab (d1 := lab E ht hm)⟩

theorem arg_const (hr : Pure r) (x : Tm S .pure Γ A) :
    RegEq sg e (.app (const r (.arr A)) x) r P :=
  PureLoop.Proofs.beta (reg (r := .app (.lam r.wk) x) E (pure_wk hr) P) (reg E hr P) (subst_wk hr x)

theorem let_const (hr : Pure r) (x : Tm S .pure Γ A) : RegEq sg e (.let_ x r.wk) r P := by
  have h : RegEq sg e (.let_ x r.wk) (r.wk.subst₁ x) P :=
    ⟨_, .letBeta (d1 := reg (r := .let_ x r.wk) E (pure_wk hr) P) (d2 := by rw [subst_wk hr]; exact reg E hr P)⟩
  rwa [subst_wk hr] at h

theorem pair_const (hr : Pure r) (x : Tm S .pure Γ (.prod A B)) :
    RegEq sg e (.letpair x r.wk.wk) r P := by
  have h : RegEq sg e (.letpair x (r.wk.subst Subst.pair)) (r.wk.subst₁ x) P :=
    ⟨_, .prodEta
      (d1 := by rw [pair_wk hr]; exact reg (r := .letpair x r.wk.wk) E (pure_wk (pure_wk hr)) P)
      (d2 := by rw [subst_wk hr]; exact reg E hr P)⟩
  rwa [pair_wk hr, subst_wk hr] at h

theorem case_const {x : Tm S .pure Γ (.sum A B)} {a : RTm I (A :: Γ) l .reg} {b : RTm I (B :: Γ) l .reg}
    (hr : Pure r) (ha : RegEq sg e a r.wk (P.wk.and (.inlTop x)))
    (hb : RegEq sg e b r.wk (P.wk.and (.inrTop x))) : RegEq sg e (.case x a b) r P := by
  refine PureLoop.Proofs.branches r ?_ ?_ (reg E hr P) ?_ (substTop_wk hr _) (substTop_wk hr _) (subst_wk hr _)
  · rw [free_wk]; exact ha
  · rw [free_wk]; exact hb
  · intro C Q _
    rw [free_wk, E.wk]
    exact reg E (pure_wk hr) Q

end Silmaril.SSA.AssertionFlowcharts.Nested.Proofs
