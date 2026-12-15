module

public import Silmaril.SSA.Krishnaswami.Conc.MetaLawLeft.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/MetaLawWeaken.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {𝓔 : CEffAlg T} {Sg : Specs I} {Ax : CAx T} {Γ : Ctx S}

theorem Assn.proof_determinate_of_entails {A : S.Ty} {Q₀ Q : Assn I (A :: Γ)} (h : Q₀.Entails Q)
    (hd : ∀ γ, (Q.fam γ).Determinate) : ∀ γ, (Q₀.fam γ).Determinate :=
  fun γ _ _ _ _ _ _ _ j₁ j₂ h₁ h₂ => hd γ j₁ j₂ (h _ h₁) (h _ h₂)

theorem Assn.proof_determinate_ren_wk_lift {A Y : S.Ty} {Q : Assn I (A :: Γ)}
    (hd : ∀ γ, (Q.fam γ).Determinate) :
    ∀ δ : I.env (Y :: Γ), ((Q.ren Ren.wk.lift).fam δ).Determinate := by
  rintro ⟨γ, y⟩ w w₁ p₁ w₂ p₂ a₁ a₂ j₁ j₂ h₁ h₂
  have h₁' : p₁ ∈ Q.sat (I.renEnv Ren.wk.lift ((γ, y), a₁)) := h₁
  have h₂' : p₂ ∈ Q.sat (I.renEnv Ren.wk.lift ((γ, y), a₂)) := h₂
  rw [I.renEnv_lift, I.renEnv_wk] at h₁' h₂'
  exact hd γ j₁ j₂ h₁' h₂'

section Laws

variable {R : CRule → Prop} {μ : Mode} {l : S.LTy} {L : LTyR T.parts Γ l}
  {t : CTm T Γ l .reg} {P : CAssn T Γ} {ε : 𝓔.E Γ}

theorem GenReg.proof_exhale_weaken_aux (hS : ∀ c, c.isGen = true → R c)
    (h : GenReg Sg Ax R (CDerOn Sg 𝓔 Ax R) μ L t P ε) :
    ∀ {A : S.Ty} (Q Q₀ : Assn I (A :: Γ)) (r : CTm T (A :: Γ) l .reg) (e : Tm S .pure Γ A)
      (F P' : CAssn T Γ), t = .exhale A Q r → Q₀.Entails Q → P'.Entails P →
      P'.Entails ((liftA T (Q₀.subst e)).star F) →
      CDerOn Sg 𝓔 Ax R (.reg μ L (.exhale A Q₀ r) P' ε) := by
  induction h with
  | rule c hR hc hs hμ hL hP hle =>
    intro A Q Q₀ r e F P' ht hQ hP' hF
    subst ht
    cases hs with
    | exhale μ₀ e₁ hd h₀ =>
      refine (CDerOn.exhale hR _ e₁ (Assn.proof_determinate_of_entails hQ hd) h₀).block_reg hS hμ hL
        (fun γ w hw => ?_) (𝓔.le_conseq hle hP')
      obtain ⟨q, f, hq, hf, hj⟩ := hF γ hw
      obtain ⟨q', f', hq', hf', hj'⟩ := hP γ (hP' γ hw)
      have hqQ : q ∈ (liftA T Q).sat (γ, I.val e γ) := ⟨hQ _ hq.1, hq.2⟩
      have ev : I.val e γ = I.val e₁ γ :=
        (hd γ (join_comm (lpart_join_iff.1 hj).1) (join_comm (lpart_join_iff.1 hj').1)
          hqQ.1 hq'.1).1
      have ef : f = f' := frame_eq_of_determinate (hd γ) hqQ (b' := I.val e₁ γ)
        ⟨hq'.1, hq'.2⟩ hj hj'
      refine ⟨q, f, ⟨?_, hq.2⟩, ef ▸ hf', hj⟩
      show q.1.1 ∈ Q₀.sat (γ, I.val e₁ γ)
      rw [← ev]
      exact hq.1
    | _ => exact absurd hc (by decide)
  | or _ _ hP ih₁ ih₂ =>
    intro A Q Q₀ r e F P' ht hQ hP' hF
    exact .conseq (hS _ rfl) _ (.or (hS _ rfl) _
      (ih₁ Q Q₀ r e F (P'.and _) ht hQ (fun _ _ hw => hw.2) fun γ _ hw => hF γ hw.1)
      (ih₂ Q Q₀ r e F (P'.and _) ht hQ (fun _ _ hw => hw.2) fun γ _ hw => hF γ hw.1))
      fun γ w hw => (hP γ (hP' γ hw)).imp (fun h => ⟨hw, h⟩) fun h => ⟨hw, h⟩
  | @ex Γ l μ L t Y P P₀ ε _ hP ih =>
    intro A Q Q₀ r e F P' ht hQ hP' hF
    subst ht
    have h' := ih (Q.ren Ren.wk.lift) (Q₀.ren Ren.wk.lift) (r.ren Ren.wk.lift) (e.ren Ren.wk)
      F.wk (P'.wk.and P₀) rfl (fun _ _ hp => hQ _ hp) (fun _ _ hw => hw.2) fun γ w hw => by
        obtain ⟨q, f, hq, hf, hj⟩ := hF γ.1 hw.1
        refine ⟨q, f, ⟨?_, hq.2⟩, hf, hj⟩
        show q.1.1 ∈ Q₀.sat (I.renEnv Ren.wk.lift (γ, I.val (e.ren Ren.wk) γ))
        obtain ⟨γ, y⟩ := γ
        rw [I.renEnv_lift, I.val_ren, I.renEnv_wk]
        exact hq.1
    exact .conseq (hS _ rfl) _ (.exReg (hS _ rfl) _ h') fun γ w hw => by
      obtain ⟨y, hy⟩ := hP γ (hP' γ hw)
      exact ⟨y, hw, hy⟩
  | bot hP =>
    intro A Q Q₀ r e F P' _ _ hP' _
    exact .of_bot hS fun γ _ hw => hP γ (hP' γ hw)

theorem GenReg.proof_exhale_widen_aux (hS : ∀ c, c.isGen = true → R c)
    (h : GenReg Sg Ax R (CDerOn Sg 𝓔 Ax R) μ L t P ε) :
    ∀ {A : S.Ty} (Q₀ Q : Assn I (A :: Γ)) (r : CTm T (A :: Γ) l .reg) (P' : CAssn T Γ),
      t = .exhale A Q₀ r → Q₀.Entails Q → (∀ γ, (Q.fam γ).Determinate) → P'.Entails P →
      CDerOn Sg 𝓔 Ax R (.reg μ L (.exhale A Q r) P' ε) := by
  induction h with
  | rule c hR hc hs hμ hL hP hle =>
    intro A Q₀ Q r P' ht hQ hd hP'
    subst ht
    cases hs with
    | exhale μ₀ e₁ hd₀ h₀ =>
      refine (CDerOn.exhale hR _ e₁ hd h₀).block_reg hS hμ hL (fun γ w hw => ?_)
        (𝓔.le_conseq hle hP')
      obtain ⟨q, f, hq, hf, hj⟩ := hP γ (hP' γ hw)
      exact ⟨q, f, ⟨hQ _ hq.1, hq.2⟩, hf, hj⟩
    | _ => exact absurd hc (by decide)
  | or _ _ hP ih₁ ih₂ =>
    intro A Q₀ Q r P' ht hQ hd hP'
    exact .conseq (hS _ rfl) _ (.or (hS _ rfl) _
      (ih₁ Q₀ Q r (P'.and _) ht hQ hd fun _ _ hw => hw.2)
      (ih₂ Q₀ Q r (P'.and _) ht hQ hd fun _ _ hw => hw.2))
      fun γ w hw => (hP γ (hP' γ hw)).imp (fun h => ⟨hw, h⟩) fun h => ⟨hw, h⟩
  | @ex Γ l μ L t Y P P₀ ε _ hP ih =>
    intro A Q₀ Q r P' ht hQ hd hP'
    subst ht
    have h' := ih (Q₀.ren Ren.wk.lift) (Q.ren Ren.wk.lift) (r.ren Ren.wk.lift) (P'.wk.and P₀) rfl
      (fun _ _ hp => hQ _ hp) (Assn.proof_determinate_ren_wk_lift hd) fun _ _ hw => hw.2
    exact .conseq (hS _ rfl) _ (.exReg (hS _ rfl) _ h') fun γ w hw => by
      obtain ⟨y, hy⟩ := hP γ (hP' γ hw)
      exact ⟨y, hw, hy⟩
  | bot hP =>
    intro A Q₀ Q r P' _ _ _ hP'
    exact .of_bot hS fun γ _ hw => hP γ (hP' γ hw)

end Laws

end Ref

end SSA
