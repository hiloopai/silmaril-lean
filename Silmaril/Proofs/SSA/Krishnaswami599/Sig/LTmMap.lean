module

public import Silmaril.SSA.Krishnaswami599.Sig.LTmMap.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Sig/LTmMap.lean
   Revision 59941fd89ed929b22063cc40433ed7d1e2c1b3ea. See docs/ssa/guides/ssa-krishnaswami-599.md. -/

public section

namespace SSA

variable {S S' : Sig}

namespace LTm

variable {Γ Δ : Ctx S} {L L₀ : S.LTy} {P : S.CTy} {A A' B C : S.Ty}

variable (h : Sig.Hom S S')

theorem proof_map_ren (t : LTm S Γ L P) {ρ : Ren Γ Δ} {ρ' : Ren (h.ctx Γ) (h.ctx Δ)}
    (H : Ren.Over h ρ ρ') : (t.ren ρ).map h = (t.map h).ren ρ' := by
  induction t generalizing Δ with
  | stoup => rfl
  | top => rfl
  | fst t ih => simp only [LTm.ren, map, ih H]
  | snd t ih => simp only [LTm.ren, map, ih H]
  | pair t s ih₁ ih₂ => simp only [LTm.ren, map, ih₁ H, ih₂ H]
  | lam r ih => simp only [LTm.ren, map, ih H.lift]
  | fix s t ih₁ ih₂ => simp only [LTm.ren, map, ih₁ H, ih₂ H]
  | app t v ih => simp only [LTm.ren, map, ih H, Tm.map_ren h v H]
  | let_ v r ih => simp only [LTm.ren, map, ih H.lift, Tm.map_ren h v H]
  | op f v r ih =>
    simp only [LTm.ren, map, ih H.lift, Tm.map_ren h v H, Tm.ren_castTy, castHead_ren_lift]
  | letpair v r ih => simp only [LTm.ren, map, ih H.lift.lift, Tm.map_ren h v H]
  | case v r₁ r₂ ih₁ ih₂ => simp only [LTm.ren, map, ih₁ H.lift, ih₂ H.lift, Tm.map_ren h v H]
  | abort v => simp only [LTm.ren, map, Tm.map_ren h v H]
  | slet t u ih₁ ih₂ => simp only [LTm.ren, map, ih₁ H, ih₂ H]

theorem proof_map_wk (t : LTm S Γ L P) : (t.wk (B := B)).map h = (t.map h).wk :=
  proof_map_ren h t Ren.Over.wk

theorem proof_map_subst (t : LTm S Γ L P) {σ : Subst Γ Δ} {σ' : Subst (h.ctx Γ) (h.ctx Δ)}
    (H : Subst.Over h σ σ') : (t.subst σ).map h = (t.map h).subst σ' := by
  induction t generalizing Δ with
  | stoup => rfl
  | top => rfl
  | fst t ih => simp only [LTm.subst, map, ih H]
  | snd t ih => simp only [LTm.subst, map, ih H]
  | pair t s ih₁ ih₂ => simp only [LTm.subst, map, ih₁ H, ih₂ H]
  | lam r ih => simp only [LTm.subst, map, ih H.lift]
  | fix s t ih₁ ih₂ => simp only [LTm.subst, map, ih₁ H, ih₂ H]
  | app t v ih => simp only [LTm.subst, map, ih H, Tm.map_subst h v H]
  | let_ v r ih => simp only [LTm.subst, map, ih H.lift, Tm.map_subst h v H]
  | op f v r ih =>
    simp only [LTm.subst, map, ih H.lift, Tm.map_subst h v H, Tm.subst_castTy,
      castHead_subst_lift]
  | letpair v r ih => simp only [LTm.subst, map, ih H.lift.lift, Tm.map_subst h v H]
  | case v r₁ r₂ ih₁ ih₂ =>
    simp only [LTm.subst, map, ih₁ H.lift, ih₂ H.lift, Tm.map_subst h v H]
  | abort v => simp only [LTm.subst, map, Tm.map_subst h v H]
  | slet t u ih₁ ih₂ => simp only [LTm.subst, map, ih₁ H, ih₂ H]

theorem proof_map_subst₁ (e : LTm S (A :: Γ) L P) (v : Tm S .pure Γ A) :
    (e.subst₁ v).map h = (e.map h).subst₁ (v.map h) :=
  proof_map_subst h e (Subst.Over.id.cons v)

theorem proof_map_subst₂ (e : LTm S (B :: A :: Γ) L P) (v : Tm S .pure Γ A)
    (w : Tm S .pure Γ B) : (e.subst₂ v w).map h = (e.map h).subst₂ (v.map h) (w.map h) :=
  proof_map_subst h e ((Subst.Over.id.cons v).cons w)

theorem proof_map_substTop (e : LTm S (A' :: Γ) L P) (v : Tm S .pure (A :: Γ) A') :
    (e.substTop v).map h = (e.map h).substTop (v.map h) :=
  proof_map_subst h e (Subst.Over.wk.cons v)

theorem proof_map_subst_pair (e : LTm S (.prod A B :: Γ) L P) :
    (e.subst Subst.pair).map h = (e.map h).subst Subst.pair :=
  proof_map_subst h e Subst.Over.pair

theorem proof_map_ssubst (u : LTm S Γ L P) (θ : LTm S Γ L₀ (.lab L)) :
    (u.ssubst θ).map h = (u.map h).ssubst (θ.map h) := by
  induction u generalizing L₀ with
  | stoup => rfl
  | top => rfl
  | fst t ih => simp only [LTm.ssubst, map, ih]
  | snd t ih => simp only [LTm.ssubst, map, ih]
  | pair t s ih₁ ih₂ => simp only [LTm.ssubst, map, ih₁, ih₂]
  | lam r ih => simp only [LTm.ssubst, map, ih, proof_map_wk]
  | fix s t ih₁ _ => simp only [LTm.ssubst, map, ih₁]
  | app t v ih => simp only [LTm.ssubst, map, ih]
  | let_ v r ih => simp only [LTm.ssubst, map, ih, proof_map_wk]
  | op f v r ih => simp only [LTm.ssubst, map, ih, proof_map_wk, castHead_ssubst_wk]
  | letpair v r ih => simp only [LTm.ssubst, map, ih, proof_map_wk]
  | case v r₁ r₂ ih₁ ih₂ => simp only [LTm.ssubst, map, ih₁, ih₂, proof_map_wk]
  | abort v => rfl
  | slet t u ih₁ _ => simp only [LTm.ssubst, map, ih₁]

theorem Pure.proof_map {u : LTm S Γ L P} (hu : u.Pure) : (u.map h).Pure := by
  induction hu with
  | stoup => exact .stoup
  | fst _ ih => exact .fst ih
  | snd _ ih => exact .snd ih
  | pair _ _ ih₁ ih₂ => exact .pair ih₁ ih₂
  | top => exact .top
  | lam _ ih => exact .lam ih
  | app v _ ih => exact .app _ ih
  | let_ v _ ih => exact .let_ _ ih
  | letpair v _ ih => exact .letpair _ ih
  | case v _ _ ih₁ ih₂ => exact .case _ ih₁ ih₂
  | abort v => exact .abort _
  | slet _ _ ih₁ ih₂ => exact .slet ih₁ ih₂

theorem proof_toE_castHead {tid lck : S.Base} (e : A = A') (t : LTm S (A :: Γ) L P) :
    (castHead e t).toE tid lck = ETm.castHead e (t.toE tid lck) := by
  subst e
  rfl

theorem proof_toE_map (tid lck : S.Base) (u : LTm S Γ L P) :
    (u.map h).toE (h.base tid) (h.base lck) = (u.toE tid lck).map h := by
  induction u with
  | stoup => rfl
  | top => rfl
  | abort v => rfl
  | fst t ih => simp only [map, toE, ETm.map, ih]
  | snd t ih => simp only [map, toE, ETm.map, ih]
  | pair t s ih₁ ih₂ => simp only [map, toE, ETm.map, ih₁, ih₂]
  | lam r ih => simp only [map, toE, ETm.map, ih]
  | fix s t ih₁ ih₂ => simp only [map, toE, ETm.map, ih₁, ih₂]
  | app t v ih => simp only [map, toE, ETm.map, ih]
  | let_ v r ih => simp only [map, toE, ETm.map, ih]
  | op f v r ih => simp only [map, toE, ETm.map, ih, proof_toE_castHead]
  | letpair v r ih => simp only [map, toE, ETm.map, ih]
  | case v r₁ r₂ ih₁ ih₂ => simp only [map, toE, ETm.map, ih₁, ih₂]
  | slet t u ih₁ ih₂ => simp only [map, toE, ETm.map, ih₁, ih₂]

end LTm

namespace LEqv

variable {Γ : Ctx S} {L : S.LTy} {P : S.CTy} {A A' : S.Ty}

theorem proof_castHead (e : A = A') {u u' : LTm S (A :: Γ) L P} (H : LEqv u u') :
    LEqv (LTm.castHead e u) (LTm.castHead e u') := by
  subst e
  exact H

theorem proof_map (h : Sig.Hom S S') {u u' : LTm S Γ L P} (H : LEqv u u') :
    LEqv (u.map h) (u'.map h) := by
  induction H with
  | refl u => exact .refl _
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | fst_congr _ ih => exact .fst_congr ih
  | snd_congr _ ih => exact .snd_congr ih
  | pair_congr _ _ ih₁ ih₂ => exact .pair_congr ih₁ ih₂
  | lam_congr _ ih => exact .lam_congr ih
  | fix_congr _ _ ih₁ ih₂ => exact .fix_congr ih₁ ih₂
  | app_congr _ hv ih => exact .app_congr ih (hv.map h)
  | let_congr hv _ ih => exact .let_congr (hv.map h) ih
  | op_congr f hv _ ih => exact .op_congr _ ((hv.map h).castTy _) (ih.proof_castHead _)
  | letpair_congr hv _ ih => exact .letpair_congr (hv.map h) ih
  | case_congr hv _ _ ih₁ ih₂ => exact .case_congr (hv.map h) ih₁ ih₂
  | abort_congr hv => exact .abort_congr (hv.map h)
  | slet_congr _ _ ih₁ ih₂ => exact .slet_congr ih₁ ih₂
  | arr_beta r v =>
    simpa only [LTm.map, LTm.proof_map_subst₁] using LEqv.arr_beta (r.map h) (v.map h)
  | arr_eta t =>
    simpa only [LTm.map, LTm.proof_map_wk, Tm.map, Var.map] using LEqv.arr_eta (t.map h)
  | fst_pair t s => exact .fst_pair _ _
  | snd_pair t s => exact .snd_pair _ _
  | pair_eta t => exact .pair_eta _
  | top_eta t => exact .top_eta _
  | letpair_beta v w r =>
    simpa only [LTm.map, Tm.map, LTm.proof_map_subst₂] using
      LEqv.letpair_beta (v.map h) (w.map h) (r.map h)
  | letpair_eta v r =>
    simpa only [LTm.map, LTm.proof_map_subst₁, LTm.proof_map_subst_pair] using
      LEqv.letpair_eta (v.map h) (r.map h)
  | case_beta_l v r₁ r₂ =>
    simpa only [LTm.map, Tm.map, LTm.proof_map_subst₁] using
      LEqv.case_beta_l (v.map h) (r₁.map h) (r₂.map h)
  | case_beta_r v r₁ r₂ =>
    simpa only [LTm.map, Tm.map, LTm.proof_map_subst₁] using
      LEqv.case_beta_r (v.map h) (r₁.map h) (r₂.map h)
  | case_eta v r =>
    simpa only [LTm.map, Tm.map, Var.map, LTm.proof_map_subst₁, LTm.proof_map_substTop] using
      LEqv.case_eta (v.map h) (r.map h)
  | zero_eta v r =>
    simpa only [LTm.map, LTm.proof_map_subst₁] using LEqv.zero_eta (v.map h) (r.map h)
  | let_beta v r =>
    simpa only [LTm.map, LTm.proof_map_subst₁] using LEqv.let_beta (v.map h) (r.map h)
  | slet_beta t u =>
    simpa only [LTm.map, LTm.proof_map_ssubst] using LEqv.slet_beta (t.map h) (u.map h)
  | fix_beta s t =>
    simpa only [LTm.map, LTm.proof_map_ssubst] using LEqv.fix_beta (s.map h) (t.map h)
  | fix_nat s u t =>
    simpa only [LTm.map, LTm.proof_map_ssubst] using
      LEqv.fix_nat (s.map h) (u.map h) (t.map h)
  | fix_diag s t =>
    simpa only [LTm.map, LTm.proof_map_ssubst] using LEqv.fix_diag (s.map h) (t.map h)
  | fix_unif s h₀ t t' hp _ ih =>
    simp only [LTm.map, LTm.proof_map_ssubst] at ih
    simpa only [LTm.map, LTm.proof_map_ssubst] using
      LEqv.fix_unif (s.map h) (h₀.map h) (t.map h) (t'.map h) (hp.proof_map h) ih

end LEqv

end SSA
