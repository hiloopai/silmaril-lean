module

public import Silmaril.SSA.Krishnaswami.Lab.Syntax.Thms
public import Silmaril.SSA.Krishnaswami.Iter.SubstLemmas.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Lab/SubstLemmas.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

namespace SSA

variable {S : Sig}

namespace SubstAlg

variable {Γ Δ Θ : Ctx S} {A B C A' : S.Ty} {ε : Eff}

theorem proof_ofRen_wk_wk :
    Subst.ofRen ((Ren.wk (A := A)).comp (Ren.wk (A := B))) = (Subst.wk₂ : Subst Γ (B :: A :: Γ)) :=
  rfl

theorem proof_lift_comp_cons (σ : Subst Γ Δ) (τ : Subst Δ Θ) (v : Tm S .pure Θ A) :
    σ.lift.comp (τ.cons v) = (σ.comp τ).cons v := by
  funext B x
  cases x with
  | z => simp [Subst.comp, Subst.lift, Subst.cons, Tm.subst]
  | s x => simp only [Subst.comp, Subst.lift, Subst.cons, Tm.wk, Tm.subst_ren]; rfl

theorem proof_renR_cons_cons_id (v : Tm S .pure Γ A) (w : Tm S .pure Γ B) (ρ : Ren Γ Δ) :
    Subst.renR (((Subst.id Γ).cons v).cons w) ρ
      = Subst.renL ρ.lift.lift (((Subst.id Δ).cons (v.ren ρ)).cons (w.ren ρ)) := by
  funext C x
  cases x with
  | z => rfl
  | s x => cases x <;> rfl

theorem proof_subst_wk₂ (a : Tm S ε Γ C) : a.subst (Subst.wk₂ (A := A) (B := B)) = a.wk.wk := by
  rw [← proof_ofRen_wk_wk, Tm.subst_ofRen, Tm.wk, Tm.wk, Tm.ren_ren]

theorem proof_pair_comp (σ : Subst Γ Δ) :
    (Subst.pair (A := A) (B := B)).comp σ.lift.lift = σ.lift.comp Subst.pair := by
  funext C x
  cases x with
  | z => simp [Subst.comp, Subst.pair, Subst.cons, Subst.lift, Tm.subst, Tm.ren, Ren.wk]
  | s x =>
    simp only [Subst.comp, Subst.pair, Subst.cons, Subst.lift, Subst.wk₂, Tm.subst, Tm.up_pure,
      Tm.wk, Tm.subst_ren]
    exact (proof_subst_wk₂ _).symm

end SubstAlg

namespace LTm

variable {Γ Δ Θ : Ctx S} {L L₀ L₁ M : S.LTy} {P : S.CTy} {A B A' : S.Ty}

@[local simp]
theorem proof_ren_id (t : LTm S Γ L P) : t.ren (Ren.id Γ) = t := by
  induction t <;> simp_all [LTm.ren]

theorem proof_ren_ren (t : LTm S Γ L P) (ρ : Ren Γ Δ) (ρ' : Ren Δ Θ) :
    (t.ren ρ).ren ρ' = t.ren (ρ.comp ρ') := by
  induction t generalizing Δ Θ <;> simp_all [LTm.ren, Tm.ren_ren, Ren.lift_comp]

theorem proof_subst_ofRen (t : LTm S Γ L P) (ρ : Ren Γ Δ) : t.subst (Subst.ofRen ρ) = t.ren ρ := by
  induction t generalizing Δ <;>
    simp_all [LTm.subst, LTm.ren, Tm.subst_ofRen, Subst.lift_ofRen]

@[local simp]
theorem proof_subst_id (t : LTm S Γ L P) : t.subst (Subst.id Γ) = t := by
  induction t <;> simp_all [LTm.subst]

theorem proof_subst_ren (t : LTm S Γ L P) (ρ : Ren Γ Δ) (σ : Subst Δ Θ) :
    (t.ren ρ).subst σ = t.subst (Subst.renL ρ σ) := by
  induction t generalizing Δ Θ <;>
    simp_all [LTm.subst, LTm.ren, Tm.subst_ren, Subst.lift_renL]

theorem proof_subst_subst (t : LTm S Γ L P) (σ : Subst Γ Δ) (τ : Subst Δ Θ) :
    (t.subst σ).subst τ = t.subst (σ.comp τ) := by
  induction t generalizing Δ Θ <;> simp_all [LTm.subst, Tm.subst_subst, Subst.lift_comp]

@[local simp]
theorem proof_ren_stoup (ρ : Ren Γ Δ) : (stoup : LTm S Γ L (.lab L)).ren ρ = stoup := rfl

@[local simp]
theorem proof_subst_stoup (σ : Subst Γ Δ) : (stoup : LTm S Γ L (.lab L)).subst σ = stoup := rfl

@[local simp]
theorem proof_subst₁_wk (t : LTm S Γ L P) (v : Tm S .pure Γ A) : t.wk.subst₁ v = t := by
  simp only [wk, subst₁, proof_subst_ren]
  exact proof_subst_id t

@[local simp]
theorem proof_subst₂_wk_wk (t : LTm S Γ L P) (v : Tm S .pure Γ A) (w : Tm S .pure Γ B) :
    t.wk.wk.subst₂ v w = t := by
  simp only [wk, subst₂, proof_subst_ren]
  exact proof_subst_id t

@[local simp]
theorem proof_subst_pair_wk (t : LTm S Γ L P) :
    t.wk.subst (Subst.pair (A := A) (B := B)) = t.wk.wk := by
  simp only [wk, proof_subst_ren, proof_ren_ren]
  exact proof_subst_ofRen t _

@[local simp]
theorem proof_substTop_wk (t : LTm S Γ L P) (h : Tm S .pure (A :: Γ) A') : t.wk.substTop h = t.wk := by
  simp only [wk, substTop, proof_subst_ren]
  exact proof_subst_ofRen t _

@[local simp]
theorem proof_substTop_var (e : LTm S (A :: Γ) L P) : e.substTop (.var .z) = e := by
  have h : (Subst.wk.cons (.var .z) : Subst (A :: Γ) (A :: Γ)) = Subst.id _ := by
    funext B x; cases x <;> rfl
  simp only [substTop, h, proof_subst_id]

theorem proof_substTop_eq (e : LTm S (A' :: Γ) L P) (h : Tm S .pure (A :: Γ) A') :
    e.substTop h = e.wk₁.subst₁ h := by
  simp only [substTop, wk₁, subst₁, proof_subst_ren]
  congr 1
  funext B x; cases x <;> rfl

@[local simp]
theorem proof_wk₁_subst₁_var (e : LTm S (A :: Γ) L P) : e.wk₁.subst₁ (.var .z) = e := by
  rw [← proof_substTop_eq, proof_substTop_var]

theorem proof_subst_pair_subst₂ (e : LTm S (.prod A B :: Γ) L P) (v : Tm S .pure Γ A)
    (w : Tm S .pure Γ B) : (e.subst Subst.pair).subst₂ v w = e.subst₁ (.pair v w) := by
  simp only [subst₂, subst₁, proof_subst_subst]
  congr 1
  funext C x
  cases x <;> simp [Subst.comp, Subst.pair, Subst.cons, Subst.wk₂, Subst.id, Tm.subst]

@[local simp]
theorem proof_stoup_ssubst (θ : Lbl S Γ L₀ L) : (stoup : LTm S Γ L (.lab L)).ssubst θ = θ := rfl

@[local simp]
theorem proof_ssubst_stoup (u : LTm S Γ L P) : u.ssubst stoup = u := by
  induction u <;> simp_all [ssubst]

theorem Pure.proof_ren {u : LTm S Γ L P} (h : u.Pure) (ρ : Ren Γ Δ) : (u.ren ρ).Pure := by
  induction h generalizing Δ with
  | stoup => exact .stoup
  | fst _ ih => exact .fst (ih ρ)
  | snd _ ih => exact .snd (ih ρ)
  | pair _ _ ih₁ ih₂ => exact .pair (ih₁ ρ) (ih₂ ρ)
  | top => exact .top
  | lam _ ih => exact .lam (ih _)
  | app v _ ih => exact .app _ (ih ρ)
  | let_ v _ ih => exact .let_ _ (ih _)
  | letpair v _ ih => exact .letpair _ (ih _)
  | case v _ _ ih₁ ih₂ => exact .case _ (ih₁ _) (ih₂ _)
  | abort v => exact .abort _
  | slet _ _ ih₁ ih₂ => exact .slet (ih₁ ρ) (ih₂ ρ)

theorem Pure.proof_subst {u : LTm S Γ L P} (h : u.Pure) (σ : Subst Γ Δ) : (u.subst σ).Pure := by
  induction h generalizing Δ with
  | stoup => exact .stoup
  | fst _ ih => exact .fst (ih σ)
  | snd _ ih => exact .snd (ih σ)
  | pair _ _ ih₁ ih₂ => exact .pair (ih₁ σ) (ih₂ σ)
  | top => exact .top
  | lam _ ih => exact .lam (ih _)
  | app v _ ih => exact .app _ (ih σ)
  | let_ v _ ih => exact .let_ _ (ih _)
  | letpair v _ ih => exact .letpair _ (ih _)
  | case v _ _ ih₁ ih₂ => exact .case _ (ih₁ _) (ih₂ _)
  | abort v => exact .abort _
  | slet _ _ ih₁ ih₂ => exact .slet (ih₁ σ) (ih₂ σ)

theorem Pure.proof_ssubst {u : LTm S Γ L P} (h : u.Pure) {θ : Lbl S Γ L₀ L} (hθ : θ.Pure) :
    (u.ssubst θ).Pure := by
  induction h generalizing L₀ with
  | stoup => exact hθ
  | fst _ ih => exact .fst (ih hθ)
  | snd _ ih => exact .snd (ih hθ)
  | pair _ _ ih₁ ih₂ => exact .pair (ih₁ hθ) (ih₂ hθ)
  | top => exact .top
  | lam _ ih => exact .lam (ih (hθ.proof_ren _))
  | app v _ ih => exact .app _ (ih hθ)
  | let_ v _ ih => exact .let_ _ (ih (hθ.proof_ren _))
  | letpair v _ ih => exact .letpair _ (ih ((hθ.proof_ren _).proof_ren _))
  | case v _ _ ih₁ ih₂ => exact .case _ (ih₁ (hθ.proof_ren _)) (ih₂ (hθ.proof_ren _))
  | abort v => exact .abort _
  | slet h₁ h₂ ih₁ _ => exact .slet (ih₁ hθ) h₂

end LTm

end SSA
