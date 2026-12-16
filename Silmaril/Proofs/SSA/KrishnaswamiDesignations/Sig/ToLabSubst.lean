module

public import Silmaril.SSA.KrishnaswamiCAS.Sig.ToLabSubst.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Sig.ETmSubst.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Sig.ToLab.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Sig/ToLabSubst.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

public section

namespace SSA.Designated

open _root_.SSA.Ref

namespace ETm

variable {S : Sig} {𝒩 : S.ThrDes} {Γ Δ : Ctx S} {L L₀ : S.LTy} {P : S.CTy} {A B A' : S.Ty}

local notation "S⁺" => 𝒩.withThr

@[local simp] theorem proof_stopLbl_ren (ρ : Ren (S := S⁺) Γ Δ) :
    (stopLbl (𝒩 := 𝒩) (Γ := Γ) (L := L)).ren ρ = stopLbl := rfl

@[local simp] theorem proof_stopLbl_subst (σ : Subst (S := S⁺) Γ Δ) :
    (stopLbl (𝒩 := 𝒩) (Γ := Γ) (L := L)).subst σ = stopLbl := by
  simp [stopLbl, LTm.subst, Tm.subst, Subst.lift]

@[local simp] theorem proof_stopLbl_ssubst (θ : LTm S⁺ Γ L₀ (.lab L)) :
    (stopLbl (𝒩 := 𝒩) (Γ := Γ) (L := L)).ssubst θ = stopLbl := rfl

theorem proof_toLab_ren (e : ETm 𝒩 Γ L P) {ρ : Ren Γ Δ} {ρ' : Ren (S := S⁺) Γ Δ}
    (H : Ren.OverL ρ ρ') : (e.ren ρ).toLab = e.toLab.ren ρ' := by
  induction e generalizing Δ with
  | stoup => rfl
  | fst t ih => simp only [ETm.ren, toLab, LTm.ren, ih H]
  | snd t ih => simp only [ETm.ren, toLab, LTm.ren, ih H]
  | pair t s iht ihs => simp only [ETm.ren, toLab, LTm.ren, iht H, ihs H]
  | top => rfl
  | lam r ih => simp only [ETm.ren, toLab, LTm.ren, ih H.lift]
  | fix s t ihs iht => simp only [ETm.ren, toLab, LTm.ren, ihs H, iht H]
  | app t v ih => simp only [ETm.ren, toLab, LTm.ren, ih H, Tm.lift_ren v H]
  | let_ v r ih => simp only [ETm.ren, toLab, LTm.ren, ih H.lift, Tm.lift_ren v H]
  | op f v r ih => simp only [ETm.ren, toLab, LTm.ren, ih H.lift, Tm.lift_ren v H]; rfl
  | letpair v r ih => simp only [ETm.ren, toLab, LTm.ren, ih H.lift.lift, Tm.lift_ren v H]
  | case v r₁ r₂ ih₁ ih₂ =>
    simp only [ETm.ren, toLab, LTm.ren, ih₁ H.lift, ih₂ H.lift, Tm.lift_ren v H]
  | abort v => simp only [ETm.ren, toLab, LTm.ren, Tm.lift_ren v H]
  | slet t u iht ihu => simp only [ETm.ren, toLab, LTm.ren, iht H, ihu H]
  | fork c r ihc ihr =>
    simp only [ETm.ren, toLab, LTm.ren, Tm.ren, ihc H, ihr H.lift, LTm.wk₁_ren_lift_lift,
      LTm.wk_ren_lift]
    rfl
  | join v r ih => simp only [ETm.ren, toLab, LTm.ren, ih H, Tm.lift_ren v H, LTm.wk_ren_lift]; rfl
  | detach v r ih => simp only [ETm.ren, toLab, LTm.ren, ih H, Tm.lift_ren v H, LTm.wk_ren_lift]; rfl
  | newlock r ih => simp only [ETm.ren, toLab, LTm.ren, Tm.ren, ih H.lift]; rfl
  | acquire v r ih =>
    simp only [ETm.ren, toLab, LTm.ren, ih H, Tm.lift_ren v H, LTm.wk_ren_lift]; rfl
  | release v r ih =>
    simp only [ETm.ren, toLab, LTm.ren, ih H, Tm.lift_ren v H, LTm.wk_ren_lift]; rfl
  | destroy v r ih =>
    simp only [ETm.ren, toLab, LTm.ren, ih H, Tm.lift_ren v H, LTm.wk_ren_lift]; rfl

theorem proof_toLab_wk (e : ETm 𝒩 Γ L P) :
    (e.wk (B := B)).toLab = LTm.wk (S := S⁺) (B := B) e.toLab :=
  proof_toLab_ren e Ren.OverL.wk

theorem proof_toLab_subst (e : ETm 𝒩 Γ L P) {σ : Subst Γ Δ} {σ' : Subst (S := S⁺) Γ Δ}
    (H : Subst.OverL σ σ') : (e.subst σ).toLab = e.toLab.subst σ' := by
  induction e generalizing Δ with
  | stoup => rfl
  | fst t ih => simp only [ETm.subst, toLab, LTm.subst, ih H]
  | snd t ih => simp only [ETm.subst, toLab, LTm.subst, ih H]
  | pair t s iht ihs => simp only [ETm.subst, toLab, LTm.subst, iht H, ihs H]
  | top => rfl
  | lam r ih => simp only [ETm.subst, toLab, LTm.subst, ih H.lift]
  | fix s t ihs iht => simp only [ETm.subst, toLab, LTm.subst, ihs H, iht H]
  | app t v ih => simp only [ETm.subst, toLab, LTm.subst, ih H, Tm.lift_subst v H]
  | let_ v r ih => simp only [ETm.subst, toLab, LTm.subst, ih H.lift, Tm.lift_subst v H]
  | op f v r ih => simp only [ETm.subst, toLab, LTm.subst, ih H.lift, Tm.lift_subst v H]; rfl
  | letpair v r ih =>
    simp only [ETm.subst, toLab, LTm.subst, ih H.lift.lift, Tm.lift_subst v H]
  | case v r₁ r₂ ih₁ ih₂ =>
    simp only [ETm.subst, toLab, LTm.subst, ih₁ H.lift, ih₂ H.lift, Tm.lift_subst v H]
  | abort v => simp only [ETm.subst, toLab, LTm.subst, Tm.lift_subst v H]
  | slet t u iht ihu => simp only [ETm.subst, toLab, LTm.subst, iht H, ihu H]
  | fork c r ihc ihr =>
    simp only [ETm.subst, toLab, LTm.subst, Tm.subst, ihc H, ihr H.lift,
      LTm.wk₁_subst_lift_lift, LTm.wk_subst_lift, Tm.up_pure]
    simp [stopLbl, LTm.subst, Tm.subst, Subst.lift]
  | join v r ih =>
    simp only [ETm.subst, toLab, LTm.subst, ih H, Tm.lift_subst v H, LTm.wk_subst_lift]; rfl
  | detach v r ih =>
    simp only [ETm.subst, toLab, LTm.subst, ih H, Tm.lift_subst v H, LTm.wk_subst_lift]; rfl
  | newlock r ih => simp only [ETm.subst, toLab, LTm.subst, Tm.subst, ih H.lift]; rfl
  | acquire v r ih =>
    simp only [ETm.subst, toLab, LTm.subst, ih H, Tm.lift_subst v H, LTm.wk_subst_lift]; rfl
  | release v r ih =>
    simp only [ETm.subst, toLab, LTm.subst, ih H, Tm.lift_subst v H, LTm.wk_subst_lift]; rfl
  | destroy v r ih =>
    simp only [ETm.subst, toLab, LTm.subst, ih H, Tm.lift_subst v H, LTm.wk_subst_lift]; rfl

theorem proof_toLab_ssubst (e : ETm 𝒩 Γ L P) (θ : ETm 𝒩 Γ L₀ (.lab L)) :
    (e.ssubst θ).toLab = e.toLab.ssubst θ.toLab := by
  induction e generalizing L₀ with
  | stoup => rfl
  | fst t ih => simp only [ETm.ssubst, toLab, LTm.ssubst, ih]
  | snd t ih => simp only [ETm.ssubst, toLab, LTm.ssubst, ih]
  | pair t s iht ihs => simp only [ETm.ssubst, toLab, LTm.ssubst, iht, ihs]
  | top => rfl
  | lam r ih => simp only [ETm.ssubst, toLab, LTm.ssubst, ih, proof_toLab_wk]
  | fix s t ihs iht => simp only [ETm.ssubst, toLab, LTm.ssubst, ihs]
  | app t v ih => simp only [ETm.ssubst, toLab, LTm.ssubst, ih]
  | let_ v r ih => simp only [ETm.ssubst, toLab, LTm.ssubst, ih, proof_toLab_wk]
  | op f v r ih => simp only [ETm.ssubst, toLab, LTm.ssubst, ih, proof_toLab_wk]; rfl
  | letpair v r ih => simp only [ETm.ssubst, toLab, LTm.ssubst, ih, proof_toLab_wk]
  | case v r₁ r₂ ih₁ ih₂ => simp only [ETm.ssubst, toLab, LTm.ssubst, ih₁, ih₂, proof_toLab_wk]
  | abort v => rfl
  | slet t u iht ihu => simp only [ETm.ssubst, toLab, LTm.ssubst, iht]
  | fork c r ihc ihr =>
    simp only [ETm.ssubst, toLab, LTm.ssubst, ihr, proof_toLab_wk, LTm.ssubst_wk_wk₁]
    rfl
  | join v r ih => simp only [ETm.ssubst, toLab, LTm.ssubst, ih, LTm.wk_ssubst]
  | detach v r ih => simp only [ETm.ssubst, toLab, LTm.ssubst, ih, LTm.wk_ssubst]
  | newlock r ih => simp only [ETm.ssubst, toLab, LTm.ssubst, ih, proof_toLab_wk]; rfl
  | acquire v r ih => simp only [ETm.ssubst, toLab, LTm.ssubst, ih, LTm.wk_ssubst]
  | release v r ih => simp only [ETm.ssubst, toLab, LTm.ssubst, ih, LTm.wk_ssubst]
  | destroy v r ih => simp only [ETm.ssubst, toLab, LTm.ssubst, ih, LTm.wk_ssubst]

theorem Pure.proof_toLab {u : ETm 𝒩 Γ L P} (h : u.Pure) : u.toLab.Pure := by
  induction h with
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

end ETm

end SSA.Designated
