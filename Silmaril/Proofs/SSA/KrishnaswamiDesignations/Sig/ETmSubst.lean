module

public import Silmaril.SSA.KrishnaswamiDesignations.Sig.ETmSubst.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Syntax/Sig/ETmSubst.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

public section

namespace SSA.Designated

open _root_.SSA.Ref

variable {S : Sig}

namespace ETm

variable {𝒩 : S.ThrDes} {Γ Δ Θ : Ctx S} {L L₀ L₁ M : S.LTy} {P : S.CTy} {A B A' : S.Ty}

variable {Γ Δ Θ : Ctx S} {L L₀ L₁ M : S.LTy} {P : S.CTy} {A B A' : S.Ty}

theorem proof_subst_pair_subst₂ (e : ETm 𝒩 (.prod A B :: Γ) L P) (v : Tm S .pure Γ A)
    (w : Tm S .pure Γ B) : (e.subst Subst.pair).subst₂ v w = e.subst₁ (.pair v w) := by
  simp only [subst₂, subst₁, subst_subst]
  congr 1
  funext C x
  cases x <;> simp [Subst.comp, Subst.pair, Subst.cons, Subst.wk₂, Subst.id, Tm.subst]

@[local simp]
theorem proof_stoup_ssubst (θ : ETm 𝒩 Γ L₀ (.lab L)) : (stoup : ETm 𝒩 Γ L (.lab L)).ssubst θ = θ := rfl

@[local simp]
theorem proof_ssubst_stoup (u : ETm 𝒩 Γ L P) : u.ssubst stoup = u := by
  induction u <;> simp_all [ssubst]

theorem Pure.proof_ren {u : ETm 𝒩 Γ L P} (h : u.Pure) (ρ : Ren Γ Δ) : (u.ren ρ).Pure := by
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

theorem Pure.proof_subst {u : ETm 𝒩 Γ L P} (h : u.Pure) (σ : Subst Γ Δ) : (u.subst σ).Pure := by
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

theorem Pure.proof_ssubst {u : ETm 𝒩 Γ L P} (h : u.Pure) {θ : ETm 𝒩 Γ L₀ (.lab L)} (hθ : θ.Pure) :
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

end ETm

namespace LTm

variable {𝒩 : S.ThrDes} {Γ Δ : Ctx S} {L L₀ : S.LTy} {P : S.CTy} {A B A' : S.Ty}

theorem Pure.proof_toE {u : LTm S Γ L P} (h : u.Pure) : (u.toDesignated 𝒩).Pure := by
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

end LTm

end SSA.Designated
