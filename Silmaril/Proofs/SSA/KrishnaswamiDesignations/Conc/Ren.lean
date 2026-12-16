module

public import Silmaril.SSA.KrishnaswamiDesignations.Conc.Ren.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Conc/Ren.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

public section

noncomputable section

namespace SSA.Designated

open _root_.SSA.Ref

open Nom

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Interpretation 𝔸 𝒟 W} {T : ThrModel I 𝒩}

namespace CTm

theorem proof_den_ren : {Γ Δ : Ctx S} → {ξ : Comp Γ} → {ζ : Comp Δ} → {l : S.LTy} → {P : S.CTy} →
    (t : CTm T Γ ξ l P) →
    (ρ : MRen ξ ζ) → (δ : I.env Δ) → (t.ren ρ).den δ = t.den (I.renEnv ρ.all δ)
  | _, _, _, _, _, _, .stoup, _, _ => rfl
  | _, _, _, _, _, _, .fst t, ρ, δ => by
      simp only [ren, den]
      rw [proof_den_ren t ρ δ]
  | _, _, _, _, _, _, .snd t, ρ, δ => by
      simp only [ren, den]
      rw [proof_den_ren t ρ δ]
  | _, _, _, _, _, _, .pair t s, ρ, δ => by
      simp only [ren, den]
      rw [proof_den_ren t ρ δ, proof_den_ren s ρ δ]
  | _, _, _, _, _, _, .top, _, _ => rfl
  | _, _, _, _, _, _, .lam r, ρ, δ => by
      simp only [ren, den]
      funext a
      erw [proof_den_ren r ρ.liftC, I.renEnv_lift]
  | _, _, _, _, _, _, .fix s t, ρ, δ => by
      simp only [ren, den]
      rw [proof_den_ren t ρ δ, proof_den_ren s ρ δ]
  | _, _, _, _, _, _, .app t v, ρ, δ => by
      simp only [ren, den]
      rw [proof_den_ren t ρ δ, Tm.lg_ren, I.val_ren]
  | _, _, _, _, _, _, .let_ v r, ρ, δ => by
      simp only [ren, den]
      erw [proof_den_ren r ρ.liftC, Tm.lg_ren, I.val_ren, I.renEnv_lift]
  | _, _, _, _, _, _, .op f v r, ρ, δ => by
      simp only [ren, den]
      rw [Tm.lg_ren, I.val_ren]
      congr 1
      funext a
      erw [proof_den_ren r ρ.liftC, I.renEnv_lift]
  | _, _, _, _, _, _, .letpair v r, ρ, δ => by
      simp only [ren, den]
      erw [proof_den_ren r ρ.liftC.liftC, Tm.lg_ren, I.val_ren, I.renEnv_lift, I.renEnv_lift]
  | _, _, _, _, _, _, .case v r₁ r₂, ρ, δ => by
      simp only [ren, den]
      rw [Tm.lg_ren, I.val_ren]
      cases I.val v.lg (I.renEnv ρ.all δ) with
      | inl a => simp only; erw [proof_den_ren r₁ ρ.liftC, I.renEnv_lift]
      | inr b => simp only; erw [proof_den_ren r₂ ρ.liftC, I.renEnv_lift]
  | _, _, _, _, _, _, .abort v, ρ, δ => (I.val v.lg (I.renEnv ρ.all δ)).elim
  | _, _, _, _, _, .lab _, .slet t u, ρ, δ => by
      simp only [ren, den]
      rw [proof_den_ren t ρ δ, proof_den_ren u ρ δ]
  | _, _, _, _, _, .reg, .slet t u, ρ, δ => by
      simp only [ren, den]
      rw [proof_den_ren t ρ δ, proof_den_ren u ρ δ]
  | _, _, _, _, _, _, .observe A P r, ρ, δ => by
      simp only [ren, den]
      rw [RTm.fam_ren]
      congr 1
      funext a
      erw [proof_den_ren r ρ.liftG, I.renEnv_lift]
  | _, _, _, _, _, _, .fork P Q c r, ρ, δ => by
      simp only [ren, den, FmlIn.ren_at]
      congr 1
      funext b
      cases b with
      | inl a => simp only; erw [proof_den_ren r ρ.liftC, I.renEnv_lift]
      | inr u => simp only; rw [proof_den_ren c ρ δ]
  | _, _, _, _, _, _, .join v r, ρ, δ => by
      simp only [ren, den]
      rw [Tm.lg_ren, I.val_ren, proof_den_ren r ρ δ]
  | _, _, _, _, _, _, .detach v r, ρ, δ => by
      simp only [ren, den]
      rw [Tm.lg_ren, I.val_ren, proof_den_ren r ρ δ]
  | _, _, _, _, _, _, .newlock R r, ρ, δ => by
      simp only [ren, den, FmlIn.ren_at]
      congr 1
      funext ℓ
      erw [proof_den_ren r ρ.liftC, I.renEnv_lift]
  | _, _, _, _, _, _, .acquire v r, ρ, δ => by
      simp only [ren, den]
      rw [Tm.lg_ren, I.val_ren, proof_den_ren r ρ δ]
  | _, _, _, _, _, _, .release v r, ρ, δ => by
      simp only [ren, den]
      rw [Tm.lg_ren, I.val_ren, proof_den_ren r ρ δ]
  | _, _, _, _, _, _, .destroy v r, ρ, δ => by
      simp only [ren, den]
      rw [Tm.lg_ren, I.val_ren, proof_den_ren r ρ δ]

end CTm

end Ref

end SSA.Designated
