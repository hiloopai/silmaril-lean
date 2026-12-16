module

public import Silmaril.SSA.Krishnaswami.Conc.Ren.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/Ren.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

namespace SSA

open Nom

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I}

namespace CTm

theorem proof_den_ren : {Γ Δ : Ctx S} → {l : S.LTy} → {P : S.CTy} → (t : CTm T Γ l P) →
    (ρ : Ren Γ Δ) → (δ : I.env Δ) → (t.ren ρ).den δ = t.den (I.renEnv ρ δ)
  | _, _, _, _, .stoup, _, _ => rfl
  | _, _, _, _, .fst t, ρ, δ => by
      simp only [ren, den]
      rw [proof_den_ren t ρ δ]
  | _, _, _, _, .snd t, ρ, δ => by
      simp only [ren, den]
      rw [proof_den_ren t ρ δ]
  | _, _, _, _, .pair t s, ρ, δ => by
      simp only [ren, den]
      rw [proof_den_ren t ρ δ, proof_den_ren s ρ δ]
  | _, _, _, _, .top, _, _ => rfl
  | _, _, _, _, .lam r, ρ, δ => by
      simp only [ren, den]
      funext a
      rw [proof_den_ren r ρ.lift, I.renEnv_lift]
  | _, _, _, _, .fix s t, ρ, δ => by
      simp only [ren, den]
      rw [proof_den_ren t ρ δ, proof_den_ren s ρ δ]
  | _, _, _, _, .app t v, ρ, δ => by
      simp only [ren, den]
      rw [proof_den_ren t ρ δ, I.val_ren]
  | _, _, _, _, .let_ v r, ρ, δ => by
      simp only [ren, den]
      rw [proof_den_ren r ρ.lift, I.val_ren, I.renEnv_lift]
  | _, _, _, _, .op f v r, ρ, δ => by
      simp only [ren, den]
      rw [I.val_ren]
      congr 1
      funext a
      rw [proof_den_ren r ρ.lift, I.renEnv_lift]
  | _, _, _, _, .letpair v r, ρ, δ => by
      simp only [ren, den]
      rw [proof_den_ren r ρ.lift.lift, I.val_ren, I.renEnv_lift, I.renEnv_lift]
  | _, _, _, _, .case v r₁ r₂, ρ, δ => by
      simp only [ren, den]
      rw [I.val_ren]
      cases I.val v (I.renEnv ρ δ) with
      | inl a => simp only; rw [proof_den_ren r₁ ρ.lift, I.renEnv_lift]
      | inr b => simp only; rw [proof_den_ren r₂ ρ.lift, I.renEnv_lift]
  | _, _, _, _, .abort v, ρ, δ => (I.val v (I.renEnv ρ δ)).elim
  | _, _, _, .lab _, .slet t u, ρ, δ => by
      simp only [ren, den]
      rw [proof_den_ren t ρ δ, proof_den_ren u ρ δ]
  | _, _, _, .reg, .slet t u, ρ, δ => by
      simp only [ren, den]
      rw [proof_den_ren t ρ δ, proof_den_ren u ρ δ]
  | _, _, _, _, .inhale A P r, ρ, δ => by
      simp only [ren, den]
      rw [RTm.fam_ren]
      congr 1
      funext a
      rw [proof_den_ren r ρ.lift, I.renEnv_lift]
  | _, _, _, _, .exhale A P r, ρ, δ => by
      simp only [ren, den]
      rw [RTm.fam_ren]
      congr 1
      funext a
      rw [proof_den_ren r ρ.lift, I.renEnv_lift]
  | _, _, _, _, .observe A P r, ρ, δ => by
      simp only [ren, den]
      rw [RTm.fam_ren]
      congr 1
      funext a
      rw [proof_den_ren r ρ.lift, I.renEnv_lift]
  | _, _, _, _, .new r, ρ, δ => by
      simp only [ren, den]
      congr 1
      funext a
      rw [proof_den_ren r ρ.lift, I.renEnv_lift]
  | _, _, _, _, .fork P Q c r, ρ, δ => by
      simp only [ren, den, FmlIn.ren_at]
      congr 1
      funext b
      cases b with
      | inl a => simp only; rw [proof_den_ren r ρ.lift, I.renEnv_lift]
      | inr u => simp only; rw [proof_den_ren c ρ δ]
  | _, _, _, _, .join v r, ρ, δ => by
      simp only [ren, den]
      rw [I.val_ren, proof_den_ren r ρ δ]
  | _, _, _, _, .detach v r, ρ, δ => by
      simp only [ren, den]
      rw [I.val_ren, proof_den_ren r ρ δ]
  | _, _, _, _, .newlock R r, ρ, δ => by
      simp only [ren, den, FmlIn.ren_at]
      congr 1
      funext ℓ
      rw [proof_den_ren r ρ.lift, I.renEnv_lift]
  | _, _, _, _, .acquire v r, ρ, δ => by
      simp only [ren, den]
      rw [I.val_ren, proof_den_ren r ρ δ]
  | _, _, _, _, .release v r, ρ, δ => by
      simp only [ren, den]
      rw [I.val_ren, proof_den_ren r ρ δ]
  | _, _, _, _, .destroy v r, ρ, δ => by
      simp only [ren, den]
      rw [I.val_ren, proof_den_ren r ρ δ]

end CTm

end Ref

end SSA
