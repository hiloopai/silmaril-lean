module

public import Silmaril.SSA.IndexedKrishnaswami.SubstOps
public import Silmaril.SSA.Krishnaswami.Iter.Eqv.Thms
public import Silmaril.SSA.Krishnaswami.Lab.Eqv.Thms
public import Silmaril.SSA.Krishnaswami.EEC.Eqv.Thms

@[expose] public section

namespace Silmaril.Proofs.SSA.IndexedKrishnaswami

open _root_.SSA SSA.Indexed

variable {α R : Type} {c : Connective α} {P Q : α → Type}

/-- The action of a single arm may be substitution or a strict let. -/
structure Switch (c : Connective α) (P Q : α → Type) (R : Type) where
  rel : R → R → Prop
  refl : ∀ x, rel x x
  trans : ∀ {x y z}, rel x y → rel y z → rel x z
  left : ∀ {a b}, P a → P (c.join a b)
  right : ∀ {a b}, P b → P (c.join a b)
  abort : P c.empty → R
  one : ∀ {a}, P a → Q a → R
  split : ∀ {a b}, P (c.join a b) → Q a → Q b → R
  nil : Q c.empty
  arms : ∀ {a b}, Q a → Q b → Q (c.join a b)
  run : ∀ {a}, P a → Q a → R
  beta : ∀ {a} (v : P a) k, rel (one v k) (run v k)
  betaL : ∀ {a b} (v : P a) (l : Q a) (r : Q b), rel (split (left v) l r) (run v l)
  betaR : ∀ {a b} (v : P b) (l : Q a) (r : Q b), rel (split (right v) l r) (run v r)
  fusion : ∀ {a b} (v : P (c.join a b)) l r, rel (run v (arms l r)) (split v l r)

namespace Switch

variable (s : Switch c P Q R)

theorem run_tag : ∀ {n} (A : Fin n → α) (k : ∀ j, Q (A j)) (i : Fin n) (v : P (A i)),
    s.rel (s.run (c.tag s.left s.right A i v) (c.pack s.nil s.arms A k)) (s.run v (k i))
  | 0, _, _, i => Fin.elim0 i
  | 1, _, _, i => Fin.cases (fun _ => s.refl _) (fun j => Fin.elim0 j) i
  | _ + 2, A, k, i => Fin.cases
      (fun v => s.trans (s.fusion _ _ _) (s.betaL v _ _))
      (fun j v => s.trans (s.fusion _ _ _) (s.trans (s.betaR _ _ _)
        (run_tag (fun a => A a.succ) (fun a => k a.succ) j v))) i

theorem switch_tag : ∀ {n} (A : Fin n → α) (k : ∀ j, Q (A j)) (i : Fin n) (v : P (A i)),
    s.rel (c.switch s.abort s.one s.split s.nil s.arms A (c.tag s.left s.right A i v) k)
      (s.run v (k i))
  | 0, _, _, i => Fin.elim0 i
  | 1, _, _, i => Fin.cases (fun v => s.beta v _) (fun j => Fin.elim0 j) i
  | _ + 2, A, k, i => Fin.cases (fun v => s.betaL v _ _) (fun j v =>
      s.trans (s.betaR _ _ _) (s.run_tag (fun a => A a.succ) (fun a => k a.succ) j v)) i

end Switch

variable {S : Sig} {Γ : Ctx S} {L : S.LTy} {C : S.Ty}

def strictSwitch : Switch sum (Tm S .imp Γ) (fun a => Tm S .imp (a :: Γ) C) (Tm S .imp Γ C) where
  rel := Eqv
  refl := .refl
  trans := .trans
  left := Tm.inl
  right := Tm.inr
  abort := Tm.abort
  one := Tm.let_
  split := Tm.case
  nil := .abort (.var .z)
  arms := Iter.arms
  run := Tm.let_
  beta _ _ := .refl _
  betaL := .case_beta_l
  betaR := .case_beta_r
  fusion v l r := (Eqv.case_bind v l r).symm

def pureSwitch : Switch sum (Tm S .pure Γ) (fun a => Tm S .pure (a :: Γ) C) (Tm S .pure Γ C) where
  rel := VEqv
  refl := .refl
  trans := .trans
  left := Tm.inl
  right := Tm.inr
  abort := Tm.abort
  one := Tm.let_
  split := Tm.case
  nil := .abort (.var .z)
  arms := Iter.arms
  run v k := k.subst₁ v
  beta := .let_beta
  betaL := .case_beta_l
  betaR := .case_beta_r
  fusion v l r := by
    simp only [Iter.arms, Tm.subst₁, Tm.subst, Subst.cons, Tm.up_pure, Tm.wk₁_subst_cons_lift,
      Subst.lift_id, Tm.subst_id]
    exact .refl _

def labSwitch : Switch sum (Tm S .pure Γ) (fun a => Reg S (a :: Γ) L) (Reg S Γ L) where
  rel := LEqv
  refl := .refl
  trans := .trans
  left := Tm.inl
  right := Tm.inr
  abort := LTm.abort
  one := LTm.let_
  split := LTm.case
  nil := .abort (.var .z)
  arms := Lab.arms
  run v k := k.subst₁ v
  beta := .let_beta
  betaL := .case_beta_l
  betaR := .case_beta_r
  fusion v l r := by
    simp only [Lab.arms, LTm.subst₁, LTm.subst, Tm.subst, Subst.cons, Tm.up_pure,
      LTm.wk₁_subst_lift_cons, Subst.lift_id, LTm.subst_id]
    exact .refl _

variable {Ξ : SSA.EEC.Ctx S} {Δ : SSA.EEC.Stoup S} {X : SSA.EEC.VTy S.Base}
  {Y : SSA.EEC.CTy S.Base} (U : SSA.EEC.Side S)

open SSA.EEC (Cmp Val VEq CEq)

def valSwitch : Switch Indexed.EEC.sum (Val S Ξ) (fun a => Val S (a :: Ξ) X) (Val S Ξ X) where
  rel := VEq U
  refl := .refl
  trans := .trans
  left := Val.inl
  right := Val.inr
  abort := Val.abort
  one := Val.let_
  split := Val.case
  nil := .abort (.var .z)
  arms := Indexed.EEC.varms
  run v k := k.subst₁ v
  beta := .let_beta
  betaL := .case_beta_l
  betaR := .case_beta_r
  fusion v l r := by
    simp only [Indexed.EEC.varms, Val.subst₁, Val.subst, SSA.EEC.Subst.cons,
      Val.wk₁_subst_cons_lift, SSA.EEC.Subst.lift_id, Val.subst_id]
    exact .refl _

def cmpSwitch : Switch Indexed.EEC.sum (Val S Ξ) (fun a => Cmp S (a :: Ξ) Δ Y) (Cmp S Ξ Δ Y) where
  rel := CEq U
  refl := .refl
  trans := .trans
  left := Val.inl
  right := Val.inr
  abort := Cmp.abort
  one := Cmp.let_
  split := Cmp.case
  nil := .abort (.var .z)
  arms := Indexed.EEC.carms
  run v k := k.subst₁ v
  beta := .let_beta
  betaL := .case_beta_l
  betaR := .case_beta_r
  fusion v l r := by
    simp only [Indexed.EEC.carms, Cmp.subst₁, Cmp.subst, Val.subst, SSA.EEC.Subst.cons,
      Cmp.wk₁_subst_cons_lift, SSA.EEC.Subst.lift_id, Cmp.subst_id]
    exact .refl _

def compSwitch :
    Switch Indexed.EEC.oplus (Cmp S Ξ Δ) (fun a => Cmp S Ξ (some a) Y) (Cmp S Ξ Δ Y) where
  rel := CEq U
  refl := .refl
  trans := .trans
  left := Cmp.inl
  right := Cmp.inr
  abort := Cmp.absurd
  one := Cmp.slet
  split := Cmp.match_
  nil := .absurd .stoup
  arms l r := .match_ .stoup l r
  run v k := k.ssubst v
  beta := .slet_beta
  betaL := .match_beta_l
  betaR := .match_beta_r
  fusion v l r := by simp only [Cmp.ssubst]; exact .refl _

end Silmaril.Proofs.SSA.IndexedKrishnaswami
