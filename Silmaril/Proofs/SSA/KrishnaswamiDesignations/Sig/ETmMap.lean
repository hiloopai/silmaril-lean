module

public import Silmaril.SSA.KrishnaswamiDesignations.Sig.ETmMap.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Sig/ETmMap.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

public section

namespace SSA.Designated

open _root_.SSA.Ref

variable {S S' : Sig}

namespace ETm

variable {𝒩 : S.ThrDes} {Γ Δ : Ctx S} {L L₀ : S.LTy} {P : S.CTy} {A A' B C : S.Ty}

variable (h : Sig.Hom S S')

theorem proof_map_ren (t : ETm 𝒩 Γ L P) {ρ : Ren Γ Δ} {ρ' : Ren (h.ctx Γ) (h.ctx Δ)}
    (H : Ren.Over h ρ ρ') : (t.ren ρ).map h = (t.map h).ren ρ' := by
  induction t generalizing Δ with
  | stoup => rfl
  | top => rfl
  | fst t ih => simp only [ETm.ren, map, ih H]
  | snd t ih => simp only [ETm.ren, map, ih H]
  | pair t s ih₁ ih₂ => simp only [ETm.ren, map, ih₁ H, ih₂ H]
  | lam r ih => simp only [ETm.ren, map, ih H.lift]
  | fix s t ih₁ ih₂ => simp only [ETm.ren, map, ih₁ H, ih₂ H]
  | app t v ih => simp only [ETm.ren, map, ih H, Tm.map_ren h v H]
  | let_ v r ih => simp only [ETm.ren, map, ih H.lift, Tm.map_ren h v H]
  | op f v r ih =>
    simp only [ETm.ren, map, ih H.lift, Tm.map_ren h v H, Tm.ren_castTy, castHead_ren_lift]
  | letpair v r ih => simp only [ETm.ren, map, ih H.lift.lift, Tm.map_ren h v H]
  | case v r₁ r₂ ih₁ ih₂ => simp only [ETm.ren, map, ih₁ H.lift, ih₂ H.lift, Tm.map_ren h v H]
  | abort v => simp only [ETm.ren, map, Tm.map_ren h v H]
  | slet t u ih₁ ih₂ => simp only [ETm.ren, map, ih₁ H, ih₂ H]
  | fork c r ih₁ ih₂ => simp only [ETm.ren, map, ih₁ H, ih₂ H.lift]
  | join v r ih => simp only [ETm.ren, map, ih H, Tm.map_ren h v H]
  | detach v r ih => simp only [ETm.ren, map, ih H, Tm.map_ren h v H]
  | newlock r ih => simp only [ETm.ren, map, ih H.lift]
  | acquire v r ih => simp only [ETm.ren, map, ih H, Tm.map_ren h v H]
  | release v r ih => simp only [ETm.ren, map, ih H, Tm.map_ren h v H]
  | destroy v r ih => simp only [ETm.ren, map, ih H, Tm.map_ren h v H]

theorem proof_map_wk (t : ETm 𝒩 Γ L P) : (t.wk (B := B)).map h = (t.map h).wk :=
  proof_map_ren h t Ren.Over.wk

theorem proof_map_subst (t : ETm 𝒩 Γ L P) {σ : Subst Γ Δ} {σ' : Subst (h.ctx Γ) (h.ctx Δ)}
    (H : Subst.Over h σ σ') : (t.subst σ).map h = (t.map h).subst σ' := by
  induction t generalizing Δ with
  | stoup => rfl
  | top => rfl
  | fst t ih => simp only [ETm.subst, map, ih H]
  | snd t ih => simp only [ETm.subst, map, ih H]
  | pair t s ih₁ ih₂ => simp only [ETm.subst, map, ih₁ H, ih₂ H]
  | lam r ih => simp only [ETm.subst, map, ih H.lift]
  | fix s t ih₁ ih₂ => simp only [ETm.subst, map, ih₁ H, ih₂ H]
  | app t v ih => simp only [ETm.subst, map, ih H, Tm.map_subst h v H]
  | let_ v r ih => simp only [ETm.subst, map, ih H.lift, Tm.map_subst h v H]
  | op f v r ih =>
    simp only [ETm.subst, map, ih H.lift, Tm.map_subst h v H, Tm.subst_castTy,
      castHead_subst_lift]
  | letpair v r ih => simp only [ETm.subst, map, ih H.lift.lift, Tm.map_subst h v H]
  | case v r₁ r₂ ih₁ ih₂ =>
    simp only [ETm.subst, map, ih₁ H.lift, ih₂ H.lift, Tm.map_subst h v H]
  | abort v => simp only [ETm.subst, map, Tm.map_subst h v H]
  | slet t u ih₁ ih₂ => simp only [ETm.subst, map, ih₁ H, ih₂ H]
  | fork c r ih₁ ih₂ => simp only [ETm.subst, map, ih₁ H, ih₂ H.lift]
  | join v r ih => simp only [ETm.subst, map, ih H, Tm.map_subst h v H]
  | detach v r ih => simp only [ETm.subst, map, ih H, Tm.map_subst h v H]
  | newlock r ih => simp only [ETm.subst, map, ih H.lift]
  | acquire v r ih => simp only [ETm.subst, map, ih H, Tm.map_subst h v H]
  | release v r ih => simp only [ETm.subst, map, ih H, Tm.map_subst h v H]
  | destroy v r ih => simp only [ETm.subst, map, ih H, Tm.map_subst h v H]

theorem proof_map_ssubst (u : ETm 𝒩 Γ L P) (θ : ETm 𝒩 Γ L₀ (.lab L)) :
    (u.ssubst θ).map h = (u.map h).ssubst (θ.map h) := by
  induction u generalizing L₀ with
  | stoup => rfl
  | top => rfl
  | fst t ih => simp only [ETm.ssubst, map, ih]
  | snd t ih => simp only [ETm.ssubst, map, ih]
  | pair t s ih₁ ih₂ => simp only [ETm.ssubst, map, ih₁, ih₂]
  | lam r ih => simp only [ETm.ssubst, map, ih, proof_map_wk]
  | fix s t ih₁ _ => simp only [ETm.ssubst, map, ih₁]
  | app t v ih => simp only [ETm.ssubst, map, ih]
  | let_ v r ih => simp only [ETm.ssubst, map, ih, proof_map_wk]
  | op f v r ih => simp only [ETm.ssubst, map, ih, proof_map_wk, castHead_ssubst_wk]
  | letpair v r ih => simp only [ETm.ssubst, map, ih, proof_map_wk]
  | case v r₁ r₂ ih₁ ih₂ => simp only [ETm.ssubst, map, ih₁, ih₂, proof_map_wk]
  | abort v => rfl
  | slet t u ih₁ _ => simp only [ETm.ssubst, map, ih₁]
  | fork c r _ ih₂ => simp only [ETm.ssubst, map, ih₂, proof_map_wk]
  | join v r ih => simp only [ETm.ssubst, map, ih]
  | detach v r ih => simp only [ETm.ssubst, map, ih]
  | newlock r ih => simp only [ETm.ssubst, map, ih, proof_map_wk]
  | acquire v r ih => simp only [ETm.ssubst, map, ih]
  | release v r ih => simp only [ETm.ssubst, map, ih]
  | destroy v r ih => simp only [ETm.ssubst, map, ih]

theorem Pure.proof_map {u : ETm 𝒩 Γ L P} (hu : u.Pure) : (u.map h).Pure := by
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

end ETm

end SSA.Designated
