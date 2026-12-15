module

public import Silmaril.SSA.Krishnaswami.Iter.Derived.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Iter/Derived.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

namespace SSA

variable {S : Sig}

open Tm

namespace Eqv

theorem proof_ren {Γ Δ : Ctx S} {A : S.Ty} {a a' : Tm S .imp Γ A} (h : Eqv a a') (ρ : Ren Γ Δ) :
    Eqv (a.ren ρ) (a'.ren ρ) := by
  induction h generalizing Δ with
  | refl a => exact .refl _
  | symm _ ih => exact (ih ρ).symm
  | trans _ _ ih₁ ih₂ => exact (ih₁ ρ).trans (ih₂ ρ)
  | pop_congr p _ ih => exact .pop_congr p (ih ρ)
  | eop_congr f _ ih => exact .eop_congr f (ih ρ)
  | let_congr _ _ ih₁ ih₂ => exact .let_congr (ih₁ ρ) (ih₂ _)
  | pair_congr _ _ ih₁ ih₂ => exact .pair_congr (ih₁ ρ) (ih₂ ρ)
  | letpair_congr _ _ ih₁ ih₂ => exact .letpair_congr (ih₁ ρ) (ih₂ _)
  | inl_congr _ ih => exact .inl_congr (ih ρ)
  | inr_congr _ ih => exact .inr_congr (ih ρ)
  | case_congr _ _ _ ih₁ ih₂ ih₃ => exact .case_congr (ih₁ ρ) (ih₂ _) (ih₃ _)
  | abort_congr _ ih => exact .abort_congr (ih ρ)
  | iter_congr _ _ ih₁ ih₂ => exact .iter_congr (ih₁ ρ) (ih₂ _)
  | let_eta a => exact .let_eta _
  | let_beta v b =>
    simp only [Tm.ren, ← up_ren, ren_subst₁]
    exact .let_beta _ _
  | let_assoc a b c =>
    simp only [Tm.ren, ren_wk₁]
    exact .let_assoc _ _ _
  | pop_bind p a => exact .pop_bind p _
  | eop_bind f a => exact .eop_bind f _
  | pair_bind a b =>
    simp only [Tm.ren, ren_wk]
    exact .pair_bind _ _
  | inl_bind a => exact .inl_bind _
  | inr_bind a => exact .inr_bind _
  | letpair_bind a c =>
    simp only [Tm.ren, ren_wk_lift_lift]
    exact .letpair_bind _ _
  | case_bind a b c =>
    simp only [Tm.ren, ren_wk₁]
    exact .case_bind _ _ _
  | abort_bind a => exact .abort_bind _
  | iter_bind a b =>
    simp only [Tm.ren, ren_wk₁]
    exact .iter_bind _ _
  | unit_eta v =>
    simp only [Tm.ren, ← up_ren]
    exact .unit_eta _
  | pair_beta a b c =>
    simp only [Tm.ren, ren_wk]
    exact .pair_beta _ _ _
  | pair_eta a => exact .pair_eta _
  | let_pair_assoc a c d =>
    simp only [Tm.ren, ren_wk₁₂]
    exact .let_pair_assoc _ _ _
  | case_beta_l a b c => exact .case_beta_l _ _ _
  | case_beta_r a b c => exact .case_beta_r _ _ _
  | case_eta a => exact .case_eta _
  | let_case a b c d =>
    simp only [Tm.ren, ren_wk₁]
    exact .let_case _ _ _ _
  | init a b b' => exact .init _ _ _
  | iter_beta a b =>
    simp only [Tm.ren, ren_wk₁₂]
    exact .iter_beta _ _
  | let_iter a b c =>
    simp only [Tm.ren, ren_wk₁]
    exact .let_iter _ _ _
  | codiag a b =>
    simp only [Tm.ren, ren_wk₁]
    exact .codiag _ _
  | unif a h b b' _ ih =>
    have ih' := ih ρ.lift
    simp only [Tm.ren, ren_wk₁, ren_substTop] at ih' ⊢
    rw [← up_ren] at ih' ⊢
    exact .unif _ _ _ _ ih'

theorem proof_wk {Γ : Ctx S} {A B : S.Ty} {a a' : Tm S .imp Γ A} (h : Eqv a a') :
    Eqv (a.wk (B := B)) a'.wk :=
  h.proof_ren _

theorem proof_wk₁ {Γ : Ctx S} {A B C : S.Ty} {a a' : Tm S .imp (B :: Γ) A} (h : Eqv a a') :
    Eqv (a.wk₁ (C := C)) a'.wk₁ :=
  h.proof_ren _

theorem proof_subst {Γ Δ : Ctx S} {A : S.Ty} {a a' : Tm S .imp Γ A} (h : Eqv a a') (σ : Subst Γ Δ) :
    Eqv (a.subst σ) (a'.subst σ) := by
  induction h generalizing Δ with
  | refl a => exact .refl _
  | symm _ ih => exact (ih σ).symm
  | trans _ _ ih₁ ih₂ => exact (ih₁ σ).trans (ih₂ σ)
  | pop_congr p _ ih => exact .pop_congr p (ih σ)
  | eop_congr f _ ih => exact .eop_congr f (ih σ)
  | let_congr _ _ ih₁ ih₂ => exact .let_congr (ih₁ σ) (ih₂ _)
  | pair_congr _ _ ih₁ ih₂ => exact .pair_congr (ih₁ σ) (ih₂ σ)
  | letpair_congr _ _ ih₁ ih₂ => exact .letpair_congr (ih₁ σ) (ih₂ _)
  | inl_congr _ ih => exact .inl_congr (ih σ)
  | inr_congr _ ih => exact .inr_congr (ih σ)
  | case_congr _ _ _ ih₁ ih₂ ih₃ => exact .case_congr (ih₁ σ) (ih₂ _) (ih₃ _)
  | abort_congr _ ih => exact .abort_congr (ih σ)
  | iter_congr _ _ ih₁ ih₂ => exact .iter_congr (ih₁ σ) (ih₂ _)
  | let_eta a =>
    simp only [Tm.subst, Subst.lift, Tm.up]
    exact .let_eta _
  | let_beta v b =>
    simp only [Tm.subst, ← up_subst, subst_subst₁]
    exact .let_beta _ _
  | let_assoc a b c =>
    simp only [Tm.subst, subst_wk₁]
    exact .let_assoc _ _ _
  | pop_bind p a =>
    simp only [Tm.subst, Subst.lift, Tm.up]
    exact .pop_bind p _
  | eop_bind f a =>
    simp only [Tm.subst, Subst.lift, Tm.up]
    exact .eop_bind f _
  | pair_bind a b =>
    simp only [Tm.subst, Subst.lift, Tm.up, Tm.ren, subst_wk]
    exact .pair_bind _ _
  | inl_bind a =>
    simp only [Tm.subst, Subst.lift, Tm.up]
    exact .inl_bind _
  | inr_bind a =>
    simp only [Tm.subst, Subst.lift, Tm.up]
    exact .inr_bind _
  | letpair_bind a c =>
    simp only [Tm.subst, Subst.lift, Tm.up, subst_wk_lift_lift]
    exact .letpair_bind _ _
  | case_bind a b c =>
    simp only [Tm.subst, Subst.lift, Tm.up, subst_wk₁]
    exact .case_bind _ _ _
  | abort_bind a =>
    simp only [Tm.subst, Subst.lift, Tm.up]
    exact .abort_bind _
  | iter_bind a b =>
    simp only [Tm.subst, Subst.lift, Tm.up, subst_wk₁]
    exact .iter_bind _ _
  | unit_eta v =>
    simp only [Tm.subst, ← up_subst]
    exact .unit_eta _
  | pair_beta a b c =>
    simp only [Tm.subst, subst_wk]
    exact .pair_beta _ _ _
  | pair_eta a =>
    simp only [Tm.subst, Subst.lift, Tm.up, Tm.ren]
    exact .pair_eta _
  | let_pair_assoc a c d =>
    simp only [Tm.subst, subst_wk₁₂]
    exact .let_pair_assoc _ _ _
  | case_beta_l a b c =>
    simp only [Tm.subst]
    exact .case_beta_l _ _ _
  | case_beta_r a b c =>
    simp only [Tm.subst]
    exact .case_beta_r _ _ _
  | case_eta a =>
    simp only [Tm.subst, Subst.lift, Tm.up]
    exact .case_eta _
  | let_case a b c d =>
    simp only [Tm.subst, subst_wk₁]
    exact .let_case _ _ _ _
  | init a b b' =>
    simp only [Tm.subst]
    exact .init _ _ _
  | iter_beta a b =>
    simp only [Tm.subst, Subst.lift, Tm.up, subst_wk₁₂]
    exact .iter_beta _ _
  | let_iter a b c =>
    simp only [Tm.subst, Subst.lift, Tm.up, subst_wk₁]
    exact .let_iter _ _ _
  | codiag a b =>
    simp only [Tm.subst, Subst.lift, Tm.up, subst_wk₁]
    exact .codiag _ _
  | unif a h b b' _ ih =>
    have ih' := ih σ.lift
    simp only [Tm.subst, Subst.lift, Tm.up, subst_wk₁, subst_substTop] at ih' ⊢
    rw [← up_subst] at ih' ⊢
    exact .unif _ _ _ _ ih'

theorem proof_let_var {Γ : Ctx S} {A B : S.Ty} (x : Var Γ A) (b : Tm S .imp (A :: Γ) B) :
    Eqv (let_ (var x) b) (b.subst₁ (var x)) := by
  simpa only [Tm.up] using Eqv.let_beta (.var x) b

theorem proof_let_var_z {Γ : Ctx S} {A B : S.Ty} (b : Tm S .imp (A :: Γ) B) :
    Eqv (let_ (var .z) b.wk₁) b :=
  (proof_let_var .z b.wk₁).trans_eq (wk₁_subst₁_var b)

theorem proof_let_pure_wk₁ {Γ : Ctx S} {A A' B : S.Ty} (h : Tm S .pure (A :: Γ) A')
    (b : Tm S .imp (A' :: Γ) B) : Eqv (let_ h.up b.wk₁) (b.substTop h) :=
  (Eqv.let_beta h b.wk₁).trans_eq (substTop_eq b h).symm

theorem proof_let_inl_var {Γ : Ctx S} {A B C : S.Ty} (b : Tm S .imp (.sum A B :: Γ) C) :
    Eqv (let_ (inl (var .z)) b.wk₁) (b.substTop (inl (var .z))) := by
  simpa only [Tm.up] using proof_let_pure_wk₁ (inl (var .z)) b

theorem proof_let_inr_var {Γ : Ctx S} {A B C : S.Ty} (b : Tm S .imp (.sum A B :: Γ) C) :
    Eqv (let_ (inr (var .z)) b.wk₁) (b.substTop (inr (var .z))) := by
  simpa only [Tm.up] using proof_let_pure_wk₁ (inr (var .z)) b

theorem proof_let_pair_var {Γ : Ctx S} {A B C : S.Ty} (e : Tm S .imp (.prod A B :: Γ) C) :
    Eqv (let_ (pair (var (.s .z)) (var .z)) e.wk₁₂) (e.subst Subst.pair) := by
  have h := Eqv.let_beta (.pair (.var (.s .z)) (.var .z)) (e.wk₁₂ (C := B) (D := A))
  simp only [Tm.up] at h
  exact h.trans_eq (subst_pair_eq e).symm

theorem proof_subst₁_congr {Γ : Ctx S} {A B : S.Ty} {v v' : Tm S .pure Γ A}
    {b b' : Tm S .imp (A :: Γ) B} (hv : Eqv (v.up : Tm S .imp Γ A) v'.up) (hb : Eqv b b') :
    Eqv (b.subst₁ v) (b'.subst₁ v') :=
  (Eqv.let_beta v b).symm.trans ((Eqv.let_congr hv hb).trans (.let_beta v' b'))

end Eqv

namespace SubstEqv

theorem proof_lift {Γ Δ : Ctx S} {A : S.Ty} {σ σ' : Subst Γ Δ} (h : SubstEqv σ σ') :
    SubstEqv (σ.lift (A := A)) σ'.lift
  | _, .z => .refl _
  | _, .s x => by
    simp only [Subst.lift, up_wk]
    exact (h x).proof_wk

end SubstEqv

namespace Eqv

theorem proof_subst_congr_right : {Γ Δ : Ctx S} → {A : S.Ty} → (a : Tm S .imp Γ A) →
    {σ σ' : Subst Γ Δ} → SubstEqv σ σ' → Eqv (a.subst σ) (a.subst σ')
  | _, _, _, .var x, _, _, h => h x
  | _, _, _, .pop p a, _, _, h => .pop_congr p (proof_subst_congr_right a h)
  | _, _, _, .eop f a, _, _, h => .eop_congr f (proof_subst_congr_right a h)
  | _, _, _, .let_ a b, _, _, h =>
      .let_congr (proof_subst_congr_right a h) (proof_subst_congr_right b h.proof_lift)
  | _, _, _, .unit, _, _, _ => .refl _
  | _, _, _, .pair a b, _, _, h => .pair_congr (proof_subst_congr_right a h) (proof_subst_congr_right b h)
  | _, _, _, .letpair a c, _, _, h =>
      .letpair_congr (proof_subst_congr_right a h) (proof_subst_congr_right c h.proof_lift.proof_lift)
  | _, _, _, .inl a, _, _, h => .inl_congr (proof_subst_congr_right a h)
  | _, _, _, .inr a, _, _, h => .inr_congr (proof_subst_congr_right a h)
  | _, _, _, .case a b c, _, _, h =>
      .case_congr (proof_subst_congr_right a h) (proof_subst_congr_right b h.proof_lift)
        (proof_subst_congr_right c h.proof_lift)
  | _, _, _, .abort a, _, _, h => .abort_congr (proof_subst_congr_right a h)
  | _, _, _, .iter a b, _, _, h =>
      .iter_congr (proof_subst_congr_right a h) (proof_subst_congr_right b h.proof_lift)

theorem proof_pair_beta_pure {Γ : Ctx S} {A B C : S.Ty} (v : Tm S .pure Γ A) (w : Tm S .pure Γ B)
    (c : Tm S .imp (B :: A :: Γ) C) : Eqv (letpair (pair v.up w.up) c) (c.subst₂ v w) := by
  have h1 := Eqv.pair_beta v.up w.up c
  have h2 := Eqv.let_beta v (let_ w.up.wk c)
  have h3 := Eqv.let_beta w (c.subst ((Subst.id Γ).cons v).lift)
  simp only [Tm.subst, wk_subst_cons, subst_id] at h2
  rw [subst₂_eq]
  exact h1.trans (h2.trans h3)

theorem proof_case_beta_l_pure {Γ : Ctx S} {A B C : S.Ty} (v : Tm S .pure Γ A)
    (b : Tm S .imp (A :: Γ) C) (c : Tm S .imp (B :: Γ) C) :
    Eqv (case (inl v.up) b c) (b.subst₁ v) :=
  (Eqv.case_beta_l v.up b c).trans (.let_beta v b)

theorem proof_case_beta_r_pure {Γ : Ctx S} {A B C : S.Ty} (v : Tm S .pure Γ B)
    (b : Tm S .imp (A :: Γ) C) (c : Tm S .imp (B :: Γ) C) :
    Eqv (case (inr v.up) b c) (c.subst₁ v) :=
  (Eqv.case_beta_r v.up b c).trans (.let_beta v c)

theorem proof_letpair_eta_pure {Γ : Ctx S} {A B C : S.Ty} (v : Tm S .pure Γ (.prod A B))
    (e : Tm S .imp (.prod A B :: Γ) C) :
    Eqv (letpair v.up (e.subst Subst.pair)) (e.subst₁ v) :=
  (Eqv.letpair_congr (.refl v.up) (proof_let_pair_var e).symm).trans <|
    (Eqv.let_pair_assoc v.up _ e).symm.trans <|
      (Eqv.let_congr (.pair_eta v.up) (.refl e)).trans (.let_beta v e)

theorem proof_case_eta_pure {Γ : Ctx S} {A B C : S.Ty} (v : Tm S .pure Γ (.sum A B))
    (e : Tm S .imp (.sum A B :: Γ) C) :
    Eqv (case v.up (e.substTop (inl (var .z))) (e.substTop (inr (var .z)))) (e.subst₁ v) :=
  (Eqv.case_congr (.refl v.up) (proof_let_inl_var e).symm (proof_let_inr_var e).symm).trans <|
    (Eqv.let_case v.up _ _ e).symm.trans <|
      (Eqv.let_congr (.case_eta v.up) (.refl e)).trans (.let_beta v e)

theorem proof_zero_eta_self {Γ : Ctx S} (v : Tm S .pure Γ .zero) :
    Eqv (v.up : Tm S .imp Γ .zero) (abort v.up) := by
  have h1 := Eqv.let_eta (abort (A := .zero) (v.up : Tm S .imp Γ .zero))
  have h2 := Eqv.init (v.up : Tm S .imp Γ .zero) (var .z) (v.up.wk (B := .zero))
  have h3 := Eqv.let_beta (abort (A := .zero) v) ((v.up : Tm S .imp Γ .zero).wk (B := .zero))
  simp only [Tm.up, subst₁_wk] at h3
  exact (h1.symm.trans (h2.trans h3)).symm

theorem proof_zero_eta_pure {Γ : Ctx S} {C : S.Ty} (v : Tm S .pure Γ .zero)
    (e : Tm S .imp (.zero :: Γ) C) : Eqv (abort v.up) (e.subst₁ v) := by
  have h0 : Eqv (v.up : Tm S .imp Γ .zero) (abort (A := .zero) v).up := by
    simpa only [Tm.up] using proof_zero_eta_self v
  have h1 : Eqv (e.subst₁ v) (e.subst₁ (abort v)) := proof_subst₁_congr h0 (.refl e)
  have h2 := Eqv.let_beta (abort (A := .zero) v) e
  have h3 := Eqv.init (v.up : Tm S .imp Γ .zero) e (abort (var .z))
  have h4 := Eqv.let_beta (abort (A := .zero) v) (abort (A := C) (var .z))
  simp only [Tm.up, Tm.subst, Subst.cons] at h2 h4
  exact ((h1.trans (h2.symm.trans (h3.trans h4))).trans
    (.abort_congr (proof_zero_eta_self v).symm)).symm

theorem proof_let_abort {Γ : Ctx S} {A B : S.Ty} (a : Tm S .imp Γ .zero) (d : Tm S .imp (A :: Γ) B) :
    Eqv (let_ (abort a) d) (abort a) := by
  have h1 : Eqv (let_ (abort (A := A) a) d) (let_ (let_ a (abort (var .z))) d) :=
    .let_congr (.abort_bind a) (.refl d)
  have h2 := Eqv.let_assoc a (abort (A := A) (var .z)) d
  have h3 : Eqv (let_ (abort (A := A) (var .z)) d.wk₁)
      (let_ (abort (var .z)) (abort (var (.s .z)))) := .init (var .z) _ _
  have h4 := Eqv.let_beta (abort (A := A) (var .z) : Tm S .pure (.zero :: Γ) A)
    (abort (A := B) (var (.s .z)))
  simp only [Tm.up, Tm.subst, Subst.cons, Subst.id] at h4
  exact h1.trans (h2.trans ((Eqv.let_congr (.refl a) (h3.trans h4)).trans (Eqv.abort_bind a).symm))

theorem proof_case_eta_var {Γ : Ctx S} {A B C : S.Ty} (e : Tm S .imp (.sum A B :: Γ) C) :
    Eqv (case (var .z) (e.substTop (inl (var .z))).wk₁ (e.substTop (inr (var .z))).wk₁) e := by
  have h := proof_case_eta_pure (var .z) e.wk₁
  simp only [Tm.up, wk₁_subst₁_var] at h
  simp only [Tm.wk₁, ren_substTop, Tm.ren]
  exact h

theorem proof_iter_beta_var {Γ : Ctx S} {A B : S.Ty} (b : Tm S .imp (A :: Γ) (.sum B A)) :
    Eqv (iter (var .z) b.wk₁) (case b (var .z) (iter (var .z) b.wk₁₂)) := by
  have h := (Eqv.iter_beta (var .z) b.wk₁).trans (proof_let_var .z _)
  have e : Tm.subst ((Subst.id (A :: Γ)).cons (var .z)) b.wk₁ = b := wk₁_subst₁_var b
  simp only [Tm.subst, Subst.lift, Tm.up] at h
  rwa [e, wk₁_wk₁₂_subst_lift_lift] at h

theorem proof_unif_var {Γ : Ctx S} {A A' B : S.Ty} (h : Tm S .pure (A :: Γ) A')
    (b : Tm S .imp (A :: Γ) (.sum B A)) (b' : Tm S .imp (A' :: Γ) (.sum B A'))
    (hyp : Eqv (case b (inl (var .z)) (inr h.up.wk₁)) (b'.substTop h)) :
    Eqv (iter (var .z) b.wk₁) (iter h.up b'.wk₁) := by
  have e1 : (case b (inl (var .z)) (inr h.up.wk₁)).wk₁ (C := A)
      = case b.wk₁ (inl (var .z)) (inr h.wk₁.up.wk₁) := by
    simp only [Tm.wk₁, Tm.ren, ren_ren, up_ren, ← Ren.lift_comp]; rfl
  have e2 : (b'.substTop h).wk₁ (C := A) = b'.wk₁.substTop h.wk₁ := ren_substTop b' h _
  have hyp' := hyp.proof_wk₁ (C := A)
  rw [e1, e2] at hyp'
  have h1 := Eqv.unif (var .z) h.wk₁ b.wk₁ b'.wk₁ hyp'
  rw [up_wk₁] at h1
  exact h1.trans (.iter_congr (proof_let_var_z h.up) (.refl _))

theorem proof_of_VEqv {Γ : Ctx S} {A : S.Ty} {v v' : Tm S .pure Γ A} (h : VEqv v v') :
    Eqv (v.up : Tm S .imp Γ A) v'.up := by
  induction h with
  | refl v => exact .refl _
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | pop_congr p _ ih => simp only [Tm.up]; exact .pop_congr p ih
  | let_congr _ _ ih₁ ih₂ => simp only [Tm.up]; exact .let_congr ih₁ ih₂
  | pair_congr _ _ ih₁ ih₂ => simp only [Tm.up]; exact .pair_congr ih₁ ih₂
  | letpair_congr _ _ ih₁ ih₂ => simp only [Tm.up]; exact .letpair_congr ih₁ ih₂
  | inl_congr _ ih => simp only [Tm.up]; exact .inl_congr ih
  | inr_congr _ ih => simp only [Tm.up]; exact .inr_congr ih
  | case_congr _ _ _ ih₁ ih₂ ih₃ => simp only [Tm.up]; exact .case_congr ih₁ ih₂ ih₃
  | abort_congr _ ih => simp only [Tm.up]; exact .abort_congr ih
  | let_beta v e => simp only [Tm.up, up_subst]; exact .let_beta v e.up
  | pair_beta v w e => simp only [Tm.up, up_subst]; exact proof_pair_beta_pure v w e.up
  | pair_eta v e => simp only [Tm.up, up_subst]; exact proof_letpair_eta_pure v e.up
  | case_beta_l v e e' => simp only [Tm.up, up_subst]; exact proof_case_beta_l_pure v e.up e'.up
  | case_beta_r v e e' => simp only [Tm.up, up_subst]; exact proof_case_beta_r_pure v e.up e'.up
  | case_eta v e => simp only [Tm.up, up_subst]; exact proof_case_eta_pure v e.up
  | zero_eta v e => simp only [Tm.up, up_subst]; exact proof_zero_eta_pure v e.up
  | unit_eta v => simp only [Tm.up]; exact .unit_eta v

end Eqv

end SSA
