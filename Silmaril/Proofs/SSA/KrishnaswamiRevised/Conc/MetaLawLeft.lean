module

public import Silmaril.SSA.KrishnaswamiRevised.Conc.MetaLawLeft.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/MetaLawLeft.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {𝓔 : CEffAlgRev T} {Sg : Specs I} {Ax : CAx T} {Γ : Ctx S}

section Laws

variable {R : CRuleRev → Prop} {μ : Mode} {l : S.LTy} {L : LTyR T.parts Γ l}
  {t : CTm T Γ l .reg} {P : CAssn T Γ} {ε : 𝓔.E Γ}

theorem GenRegRev.proof_observe_beta_aux (hS : ∀ c, c.isGen = true → R c)
    (hE : ¬ R .eqEffectReg) (hE' : ¬ R .eqEffectLab)
    (h : GenRegRev Sg Ax R (CDerOnRev Sg 𝓔 Ax R) μ L t P ε) :
    ∀ {A : S.Ty} (Q : Assn I (A :: Γ)) (r : CTm T (A :: Γ) l .reg) (e : Tm S .pure Γ A)
      (P' : CAssn T Γ), t = .observe A Q r → P'.Entails P →
      P'.Entails ((liftA T (Q.subst e)).star .top) →
      CDerOnRev Sg 𝓔 Ax R (.reg μ L (r.subst₁ e) P' ε) := by
  induction h with
  | rule c hR hc hs hμ hL hP hle =>
    intro A Q r e P' ht hP' hQ
    subst ht
    obtain ⟨e₀, F, ε₀, rfl, rfl, hf, h₀⟩ := CStepRev.observe_inv hc hs
    have h₁ := h₀.subst_typing (hS _ rfl) hE hE' trivial ((Subst.id _).cons e)
    simp only [CJudgRev.subst] at h₁
    rw [LTyR.substS_wk_cons, LTyR.substS_id, CEffAlgRev.subst_wk_cons, 𝓔.subst_id] at h₁
    refine h₁.block_reg hS hμ hL (fun γ w hw => ?_)
      (𝓔.le_trans (CEffAlgRev.le_seq_right _ _ _) (𝓔.le_conseq hle hP'))
    have hw₀ := hP γ (hP' γ hw)
    refine ⟨?_, ?_⟩
    · show w ∈ ((liftA T (Q.subst e₀)).star F).sat (T.parts.substEnv (Subst.id _) γ)
      rw [T.parts.substEnv_id]
      exact hw₀
    · show T.parts.val e γ = T.parts.val e₀ (T.parts.substEnv (Subst.id _) γ)
      rw [T.parts.substEnv_id]
      exact val_eq_of_functional hf (hQ γ hw) hw₀
  | or _ _ hP ih₁ ih₂ =>
    intro A Q r e P' ht hP' hQ
    exact .conseq (hS _ rfl) _ (.or (hS _ rfl) _
      (ih₁ Q r e (P'.and _) ht (fun _ _ hw => hw.2) fun γ _ hw => hQ γ hw.1)
      (ih₂ Q r e (P'.and _) ht (fun _ _ hw => hw.2) fun γ _ hw => hQ γ hw.1))
      fun γ w hw => (hP γ (hP' γ hw)).imp (fun h => ⟨hw, h⟩) fun h => ⟨hw, h⟩
  | @ex Γ l μ L t B P P₀ ε _ hP ih =>
    intro A Q r e P' ht hP' hQ
    subst ht
    have h' := ih (Q.ren Ren.wk.lift) (r.ren Ren.wk.lift) (e.ren Ren.wk) (P'.wk.and P₀) rfl
      (fun _ _ hw => hw.2) fun γ w hw => by
        obtain ⟨q, f, hq, hf, hj⟩ := hQ γ.1 hw.1
        refine ⟨q, f, ⟨?_, hq.2⟩, hf, hj⟩
        show q.1.1 ∈ Q.sat (I.renEnv Ren.wk.lift (γ, I.val (e.ren Ren.wk) γ))
        obtain ⟨γ, y⟩ := γ
        rw [I.renEnv_lift, I.val_ren, I.renEnv_wk]
        exact hq.1
    rw [CTm.subst₁_wk] at h'
    exact .conseq (hS _ rfl) _ (.exReg (hS _ rfl) _ h') fun γ w hw => by
      obtain ⟨y, hy⟩ := hP γ (hP' γ hw)
      exact ⟨y, hw, hy⟩
  | bot hP =>
    intro A Q r e P' _ hP' _
    exact .of_bot hS fun γ _ hw => hP γ (hP' γ hw)

theorem GenRegRev.proof_new_discard_aux (hS : ∀ c, c.isGen = true → R c)
    (h : GenRegRev Sg Ax R (CDerOnRev Sg 𝓔 Ax R) μ L t P ε) :
    ∀ (r : CTm T Γ l .reg) (P' : CAssn T Γ), t = .new r.wk → P'.Entails P →
      CDerOnRev Sg 𝓔 Ax R (.reg μ L r P' ε) := by
  induction h with
  | rule c hR hc hs hμ hL hP hle =>
    intro r P' ht hP'
    subst ht
    obtain ⟨ε₀, rfl, h₀⟩ := CStepRev.new_inv hc hs
    refine (CDerOnRev.exReg (hS _ rfl) _ h₀).block_reg hS hμ hL (fun γ w hw => ?_)
      (𝓔.le_trans (CEffAlgRev.le_seq_right _ _ _) (𝓔.le_conseq hle hP'))
    obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset (supp (𝔸 := 𝔸) γ)
    refine ⟨T.parts.ofName x, hP γ (hP' γ hw), ?_⟩
    exact Finset.disjoint_of_subset_left (supp_ofName_subset x)
      (Finset.disjoint_singleton_left.2 hx)
  | or _ _ hP ih₁ ih₂ =>
    intro r P' ht hP'
    exact .conseq (hS _ rfl) _ (.or (hS _ rfl) _
      (ih₁ r (P'.and _) ht fun _ _ hw => hw.2) (ih₂ r (P'.and _) ht fun _ _ hw => hw.2))
      fun γ w hw => (hP γ (hP' γ hw)).imp (fun h => ⟨hw, h⟩) fun h => ⟨hw, h⟩
  | @ex Γ l μ L t B P P₀ ε _ hP ih =>
    intro r P' ht hP'
    subst ht
    have h' := ih r.wk (P'.wk.and P₀) (by
      show CTm.new (r.wk.ren Ren.wk.lift) = CTm.new (r.wk.ren Ren.wk)
      rw [CTm.ren_ren, CTm.ren_ren]
      rfl) fun _ _ hw => hw.2
    exact .conseq (hS _ rfl) _ (.exReg (hS _ rfl) _ h') fun γ w hw => by
      obtain ⟨y, hy⟩ := hP γ (hP' γ hw)
      exact ⟨y, hw, hy⟩
  | bot hP =>
    intro r P' _ hP'
    exact .of_bot hS fun γ _ hw => hP γ (hP' γ hw)

end Laws

section Laws

variable {R : CRuleRev → Prop} {μ : Mode} {l : S.LTy} {L : LTyR T.parts Γ l}
  {t : CTm T Γ l .reg} {P : CAssn T Γ} {ε : 𝓔.E Γ}

theorem GenRegRev.proof_exhale_frame_aux (hF : 𝓔.LeEnv) (hS : ∀ c, c.isGen = true → R c)
    (h : GenRegRev Sg Ax R (CDerOnRev Sg 𝓔 Ax R) μ L t P ε) :
    ∀ {B : S.Ty} (Q : Assn I (B :: Γ)) (s : CTm T Γ l .reg) (P' : CAssn T Γ),
      t = .exhale B Q s.wk → P'.Entails P →
      CDerOnRev Sg 𝓔 Ax R (.reg μ L s (Assn.framesOf Q P') ε) := by
  induction h with
  | rule c hR hc hs hμ hL hP hle =>
    intro B Q s P' ht hP'
    subst ht
    obtain ⟨e₁, F₁, ε₁, rfl, rfl, hd, h₀⟩ := CStepRev.exhale_inv hc hs
    refine (CDerOnRev.exReg (hS _ rfl) _ h₀).block_reg hS hμ hL (fun γ f hf => ?_)
      (𝓔.le_trans (CEffAlgRev.le_seq_right _ _ _)
        (hF hle fun γ ⟨_, _, _, w, _, hw, _⟩ => ⟨w, hP' γ hw⟩))
    obtain ⟨b, q, w, hq, hw, hj⟩ := hf
    obtain ⟨q', f', hq', hf', hj'⟩ := hP γ (hP' γ hw)
    have e : f = f' := frame_eq_of_determinate (hd γ) hq
      (b' := I.val e₁ γ) ⟨hq'.1, hq'.2⟩ hj hj'
    exact ⟨T.parts.val e₁ γ, e ▸ hf', rfl⟩
  | or _ _ hP ih₁ ih₂ =>
    intro B Q s P' ht hP'
    exact .conseq (hS _ rfl) _ (.or (hS _ rfl) _
      (ih₁ Q s (P'.and _) ht fun _ _ hw => hw.2) (ih₂ Q s (P'.and _) ht fun _ _ hw => hw.2))
      fun γ f ⟨b, q, w, hq, hw, hj⟩ => by
        rcases hP γ (hP' γ hw) with h | h
        · exact Or.inl ⟨b, q, w, hq, ⟨hw, h⟩, hj⟩
        · exact Or.inr ⟨b, q, w, hq, ⟨hw, h⟩, hj⟩
  | @ex Γ l μ L t Y P P₀ ε _ hP ih =>
    intro B Q s P' ht hP'
    subst ht
    have h' := ih (Q.ren Ren.wk.lift) s.wk (P'.wk.and P₀) (by
      show CTm.exhale B _ (s.wk.ren Ren.wk.lift) = CTm.exhale B _ (s.wk.ren Ren.wk)
      rw [CTm.ren_ren, CTm.ren_ren]
      rfl) fun _ _ hw => hw.2
    exact .conseq (hS _ rfl) _ (.exReg (hS _ rfl) _ h') fun γ f ⟨b, q, w, hq, hw, hj⟩ => by
      obtain ⟨y, hy⟩ := hP γ (hP' γ hw)
      refine ⟨y, b, q, w, ⟨?_, hq.2⟩, ⟨hw, hy⟩, hj⟩
      show q.1.1 ∈ Q.sat (I.renEnv Ren.wk.lift ((γ, y), b))
      rw [I.renEnv_lift, I.renEnv_wk]
      exact hq.1
  | bot hP =>
    intro B Q s P' _ hP'
    exact .of_bot hS fun γ _ ⟨_, _, w, _, hw, _⟩ => (hP γ (hP' γ hw)).elim

theorem GenRegRev.proof_inhale_exhale_aux (hF : 𝓔.LeEnv) (hS : ∀ c, c.isGen = true → R c)
    (hI : ¬ R .roInv) (hE : ¬ R .eqEffectReg) (hE' : ¬ R .eqEffectLab)
    (h : GenRegRev Sg Ax R (CDerOnRev Sg 𝓔 Ax R) μ L t P ε) :
    ∀ {A B : S.Ty} (Q : Assn I (A :: Γ)) (Q' : Assn I (B :: A :: Γ)) (r : CTm T Γ l .reg)
      (P' : CAssn T Γ), t = .inhale A Q (.exhale B Q' r.wk.wk) →
      (∀ (δ : I.env (A :: Γ)) (p : W), p ∈ Q.sat δ → ∃ b : I.ty B, p ∈ Q'.sat (δ, b)) →
      P'.Entails P → CDerOnRev Sg 𝓔 Ax R (.reg μ L r (P'.and (Assn.availAt Q)) ε) := by
  induction h with
  | @rule Γ l μ μ₀ L L₀ t P P₀ ε ε₁ c hR hc hs hμ hL hP hle =>
    intro A B Q Q' r P' ht hQ hP'
    subst ht
    obtain ⟨ε₀, rfl, -, h₀⟩ := CStepRev.inhale_inv hc hs
    have h₁ := GenRegRev.proof_exhale_frame_aux hF hS (h₀.gen_reg hS hI hE hE') Q' r.wk _ rfl
      fun _ _ hw => hw
    refine (CDerOnRev.exReg (hS _ rfl) _ h₁).block_reg hS hμ hL (fun γ f hf => ?_)
      (𝓔.le_trans (CEffAlgRev.le_seq_right _ _ _) (𝓔.le_conseq hle fun γ _ hw => hP' γ hw.1))
    obtain ⟨hf, a, p, hp, wp, hj⟩ := hf
    obtain ⟨b, hb⟩ := hQ (γ, a) p hp
    exact ⟨a, b, ((p, emp), Obs.none), ((wp, f.1.2), f.2), ⟨hb, rfl, rfl⟩,
      ⟨((p, emp), Obs.none), f, ⟨hp, rfl, rfl⟩, hP γ (hP' γ hf),
        lpart_join_iff.2 ⟨join_comm hj, join_comm (join_emp _), join_comm (join_emp _)⟩⟩,
      lpart_join_iff.2 ⟨join_comm hj, join_comm (join_emp _), join_comm (join_emp _)⟩⟩
  | or _ _ hP ih₁ ih₂ =>
    intro A B Q Q' r P' ht hQ hP'
    exact .conseq (hS _ rfl) _ (.or (hS _ rfl) _
      (ih₁ Q Q' r (P'.and _) ht hQ fun _ _ hw => hw.2)
      (ih₂ Q Q' r (P'.and _) ht hQ fun _ _ hw => hw.2))
      fun γ f hf => (hP γ (hP' γ hf.1)).imp (fun h => ⟨⟨hf.1, h⟩, hf.2⟩)
        fun h => ⟨⟨hf.1, h⟩, hf.2⟩
  | @ex Γ l μ L t Y P P₀ ε _ hP ih =>
    intro A B Q Q' r P' ht hQ hP'
    subst ht
    have h' := ih (Q.ren Ren.wk.lift) (Q'.ren Ren.wk.lift.lift) r.wk (P'.wk.and P₀) (by
      show CTm.inhale A _ (CTm.exhale B _ (r.wk.wk.ren Ren.wk.lift.lift)) =
        CTm.inhale A _ (CTm.exhale B _ ((r.wk.ren Ren.wk).ren Ren.wk))
      rw [CTm.ren_ren, CTm.ren_ren, CTm.ren_ren, CTm.ren_ren]
      rfl) (fun δ p hp => by
        obtain ⟨⟨γ, y⟩, a⟩ := δ
        have hp' : p ∈ Q.sat (I.renEnv Ren.wk.lift ((γ, y), a)) := hp
        rw [I.renEnv_lift, I.renEnv_wk] at hp'
        obtain ⟨b, hb⟩ := hQ (γ, a) p hp'
        refine ⟨b, ?_⟩
        show p ∈ Q'.sat (I.renEnv Ren.wk.lift.lift (((γ, y), a), b))
        rw [I.renEnv_lift, I.renEnv_lift, I.renEnv_wk]
        exact hb) fun _ _ hw => hw.2
    exact .conseq (hS _ rfl) _ (.exReg (hS _ rfl) _ h') fun γ f hf => by
      obtain ⟨hf, a, p, hp, wp, hj⟩ := hf
      obtain ⟨y, hy⟩ := hP γ (hP' γ hf)
      refine ⟨y, ⟨hf, hy⟩, a, p, ?_, wp, hj⟩
      show p ∈ Q.sat (I.renEnv Ren.wk.lift ((γ, y), a))
      rw [I.renEnv_lift, I.renEnv_wk]
      exact hp
  | bot hP =>
    intro A B Q Q' r P' _ _ hP'
    exact .of_bot hS fun γ _ hw => hP γ (hP' γ hw.1)

end Laws

section Laws

variable {R : CRuleRev → Prop} {μ : Mode} {l : S.LTy} {L : LTyR T.parts Γ l}
  {t : CTm T Γ l .reg} {P : CAssn T Γ} {ε : 𝓔.E Γ}

theorem GenRegRev.proof_new_inhale_exhale_aux (hF : 𝓔.LeEnv) (hS : ∀ c, c.isGen = true → R c)
    (hI : ¬ R .roInv) (hE : ¬ R .eqEffectReg) (hE' : ¬ R .eqEffectLab)
    (h : GenRegRev Sg Ax R (CDerOnRev Sg 𝓔 Ax R) μ L t P ε) :
    ∀ {A B : S.Ty} (Q : Assn I (A :: .base I.loc :: Γ)) (Q' : Assn I (B :: A :: .base I.loc :: Γ))
      (r : CTm T Γ l .reg) (P' : CAssn T Γ),
      t = .new (.inhale A Q (.exhale B Q' r.wk.wk.wk)) →
      (∀ (δ : I.env (A :: .base I.loc :: Γ)) (p : W), p ∈ Q.sat δ →
        ∃ b : I.ty B, p ∈ Q'.sat (δ, b)) →
      P'.Entails P → CDerOnRev Sg 𝓔 Ax R (.reg μ L r (P'.and (Assn.availNuAt Q)) ε) := by
  induction h with
  | @rule Γ l μ μ₀ L L₀ t P P₀ ε ε₁ c hR hc hs hμ hL hP hle =>
    intro A B Q Q' r P' ht hQ hP'
    subst ht
    obtain ⟨ε₀, rfl, h₀⟩ := CStepRev.new_inv hc hs
    have h₁ := GenRegRev.proof_inhale_exhale_aux hF hS hI hE hE' (h₀.gen_reg hS hI hE hE') Q Q' r.wk _ rfl
      hQ fun _ _ hw => hw
    refine (CDerOnRev.exReg (hS _ rfl) _ h₁).block_reg hS hμ hL (fun γ f hf => ?_)
      (𝓔.le_trans (CEffAlgRev.le_seq_right _ _ _) (𝓔.le_conseq hle fun γ _ hw => hP' γ hw.1))
    obtain ⟨hf, hav⟩ := hf
    obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset (supp (𝔸 := 𝔸) γ ∪ supp (𝔸 := 𝔸) f.1.1)
    rw [Finset.mem_union, not_or] at hx
    exact ⟨T.parts.ofName x, ⟨hP γ (hP' γ hf), Finset.disjoint_of_subset_left
      (supp_ofName_subset x) (Finset.disjoint_singleton_left.2 hx.1)⟩, hav x hx.1 hx.2⟩
  | or _ _ hP ih₁ ih₂ =>
    intro A B Q Q' r P' ht hQ hP'
    exact .conseq (hS _ rfl) _ (.or (hS _ rfl) _
      (ih₁ Q Q' r (P'.and _) ht hQ fun _ _ hw => hw.2)
      (ih₂ Q Q' r (P'.and _) ht hQ fun _ _ hw => hw.2))
      fun γ f hf => (hP γ (hP' γ hf.1)).imp (fun h => ⟨⟨hf.1, h⟩, hf.2⟩)
        fun h => ⟨⟨hf.1, h⟩, hf.2⟩
  | @ex Γ l μ L t Y P P₀ ε _ hP ih =>
    intro A B Q Q' r P' ht hQ hP'
    subst ht
    have h' := ih (Q.ren Ren.wk.lift.lift) (Q'.ren Ren.wk.lift.lift.lift) r.wk (P'.wk.and P₀) (by
      show CTm.new (CTm.inhale A _ (CTm.exhale B _ (r.wk.wk.wk.ren Ren.wk.lift.lift.lift))) =
        CTm.new (CTm.inhale A _ (CTm.exhale B _ (((r.wk.ren Ren.wk).ren Ren.wk).ren Ren.wk)))
      rw [CTm.ren_ren, CTm.ren_ren, CTm.ren_ren, CTm.ren_ren, CTm.ren_ren, CTm.ren_ren]
      rfl) (fun δ p hp => by
        obtain ⟨⟨⟨γ, y⟩, x⟩, a⟩ := δ
        have hp' : p ∈ Q.sat (I.renEnv Ren.wk.lift.lift (((γ, y), x), a)) := hp
        rw [I.renEnv_lift, I.renEnv_lift, I.renEnv_wk] at hp'
        obtain ⟨b, hb⟩ := hQ ((γ, x), a) p hp'
        refine ⟨b, ?_⟩
        show p ∈ Q'.sat (I.renEnv Ren.wk.lift.lift.lift ((((γ, y), x), a), b))
        rw [I.renEnv_lift, I.renEnv_lift, I.renEnv_lift, I.renEnv_wk]
        exact hb) fun _ _ hw => hw.2
    exact .conseq (hS _ rfl) _ (.exReg (hS _ rfl) _ h') fun γ f hf => by
      obtain ⟨hf, hav⟩ := hf
      obtain ⟨y, hy⟩ := hP γ (hP' γ hf)
      refine ⟨y, ⟨hf, hy⟩, fun x hx hx' => ?_⟩
      have hx₀ : x ∉ supp (𝔸 := 𝔸) γ := fun h => hx (by
        rw [supp_prod]
        exact Finset.mem_union_left _ h)
      obtain ⟨a, p, hp, wp, hj⟩ := hav x hx₀ hx'
      refine ⟨a, p, ?_, wp, hj⟩
      show p ∈ Q.sat (I.renEnv Ren.wk.lift.lift (((γ, y), I.ofName x), a))
      rw [I.renEnv_lift, I.renEnv_lift, I.renEnv_wk]
      exact hp
  | bot hP =>
    intro A B Q Q' r P' _ _ hP'
    exact .of_bot hS fun γ _ hw => hP γ (hP' γ hw.1)

end Laws

end Ref

end SSA
