module

public import Silmaril.SSA.KrishnaswamiDec16.Conc.MetaBetaLab.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/MetaBetaLab.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I} {𝓔 : CEffAlgD16 T} {Sg : SpecsD16 I} {Ax : CAxD16 T}

section Inv

variable {R : Bool → CRuleD16 → Prop} {Γ : Ctx S} {μ : Mode} {l k : S.LTy} {L : LTyRD16 T.parts Γ l}
  {t : CTmD16 T Γ l (.lab k)} {M : LTyRD16 T.parts Γ k}

theorem GenLabD16.proof_fst_inv_aux (hS : ∀ c, c.isGen = true → R false c)
    (h : GenLabD16 Sg Ax R (CDerOnD16 Sg 𝓔 Ax R) μ L t M) : FstInvD16 Sg 𝓔 Ax R μ L t M := by
  induction h with
  | @rule Γ l k μ μ₀ L L₀ t M M₀ c hR hc hs hμ hL hM =>
    cases t <;> try exact trivial
    obtain ⟨M₂, h⟩ := CStepD16.fst_inv hc hs
    exact ⟨M₂, h.block_lab hS hμ hL (.prod hM (SubDD16.refl _))⟩
  | @meet Γ l k μ L t M M₁ M₂ _ _ hM ih₁ ih₂ =>
    cases t <;> try exact trivial
    obtain ⟨N₁, h₁⟩ := ih₁
    obtain ⟨N₂, h₂⟩ := ih₂
    exact ⟨N₁.meet N₂, .subLab (hS _ rfl) _ (.meet (hS _ rfl) _ h₁ h₂)
      (.prod hM (SubDD16.refl _))⟩
  | @ex Γ l k μ L t A M M₀ _ hM ih =>
    cases t <;> try exact trivial
    obtain ⟨N, h⟩ := ih
    exact ⟨N.ex, .subLab (hS _ rfl) _ (.exLab (hS _ rfl) _ h) (.prod hM (SubDD16.refl _))⟩

theorem GenLabD16.proof_snd_inv_aux (hS : ∀ c, c.isGen = true → R false c)
    (h : GenLabD16 Sg Ax R (CDerOnD16 Sg 𝓔 Ax R) μ L t M) : SndInvD16 Sg 𝓔 Ax R μ L t M := by
  induction h with
  | @rule Γ l k μ μ₀ L L₀ t M M₀ c hR hc hs hμ hL hM =>
    cases t <;> try exact trivial
    obtain ⟨M₁, h⟩ := CStepD16.snd_inv hc hs
    exact ⟨M₁, h.block_lab hS hμ hL (.prod (SubDD16.refl _) hM)⟩
  | @meet Γ l k μ L t M M₁ M₂ _ _ hM ih₁ ih₂ =>
    cases t <;> try exact trivial
    obtain ⟨N₁, h₁⟩ := ih₁
    obtain ⟨N₂, h₂⟩ := ih₂
    exact ⟨N₁.meet N₂, .subLab (hS _ rfl) _ (.meet (hS _ rfl) _ h₁ h₂)
      (.prod (SubDD16.refl _) hM)⟩
  | @ex Γ l k μ L t A M M₀ _ hM ih =>
    cases t <;> try exact trivial
    obtain ⟨N, h⟩ := ih
    exact ⟨N.ex, .subLab (hS _ rfl) _ (.exLab (hS _ rfl) _ h) (.prod (SubDD16.refl _) hM)⟩

theorem GenLabD16.proof_pair_inv_aux (hS : ∀ c, c.isGen = true → R false c)
    (h : GenLabD16 Sg Ax R (CDerOnD16 Sg 𝓔 Ax R) μ L t M) : PairInvD16 Sg 𝓔 Ax R μ L t M := by
  induction h with
  | @rule Γ l k μ μ₀ L L₀ t M M₀ c hR hc hs hμ hL hM =>
    cases t <;> try exact trivial
    obtain ⟨M₁, M₂, rfl, h₁, h₂⟩ := CStepD16.pair_inv hc hs
    cases hM with
    | prod hM₁ hM₂ => exact ⟨h₁.block_lab hS hμ hL hM₁, h₂.block_lab hS hμ hL hM₂⟩
  | @meet Γ l k μ L t M M₁ M₂ _ _ hM ih₁ ih₂ =>
    cases t <;> try exact trivial
    cases M₁ with
    | prod A₁ B₁ =>
      cases M₂ with
      | prod A₂ B₂ =>
        cases hM with
        | prod hA hB =>
          exact ⟨.subLab (hS _ rfl) _ (.meet (hS _ rfl) _ ih₁.1 ih₂.1) hA,
            .subLab (hS _ rfl) _ (.meet (hS _ rfl) _ ih₁.2 ih₂.2) hB⟩
  | @ex Γ l k μ L t A M M₀ _ hM ih =>
    cases t <;> try exact trivial
    cases M₀ with
    | prod A₀ B₀ =>
      cases hM with
      | prod hA hB =>
        exact ⟨.subLab (hS _ rfl) _ (.exLab (hS _ rfl) _ ih.1) hA,
          .subLab (hS _ rfl) _ (.exLab (hS _ rfl) _ ih.2) hB⟩

end Inv

theorem CTmD16.proof_subst₁_wk {Γ : Ctx S} {l : S.LTy} {A B : S.Ty} (r : CTmD16 T (A :: Γ) l .reg)
    (v : Tm S .pure Γ A) :
    (r.ren (Ren.wk (A := B)).lift).subst₁ (v.ren Ren.wk) = (r.subst₁ v).wk := by
  rw [CTmD16.wk_eq_subst (r.subst₁ v), CTmD16.subst_subst₁, Subst.lift_ofRen, CTmD16.subst_ofRen,
    Tm.subst_ofRen]

section Arr

variable {R : Bool → CRuleD16 → Prop} {Γ : Ctx S} {μ : Mode} {l k : S.LTy} {L : LTyRD16 T.parts Γ l}
  {t : CTmD16 T Γ l (.lab k)} {M : LTyRD16 T.parts Γ k}

theorem GenLabD16.proof_lam_beta_aux (hS : ∀ c, c.isGen = true → R false c) (hE : ¬ R false .eqEffectReg)
    (hE' : ¬ R false .eqEffectLab)
    (h : GenLabD16 Sg Ax R (CDerOnD16 Sg 𝓔 Ax R) μ L t M) : LamBetaD16 Sg 𝓔 Ax R μ L t M := by
  induction h with
  | @rule Γ l k μ μ₀ L L₀ t M M₀ c hR hc hs hμ hL hM =>
    cases t <;> try exact trivial
    obtain ⟨P₀, ε₀, rfl, h₀⟩ := CStepD16.lam_inv hc hs
    cases hM with
    | arr hP hφ =>
      intro v Q hQ
      have h₁ := h₀.subst_typing (hS _ rfl) hE hE' trivial ((Subst.id Γ).cons v)
      simp only [CJudgD16.subst] at h₁
      rw [LTyRD16.substS_wk_cons, LTyRD16.substS_id] at h₁
      refine ⟨_, h₁.block_reg hS hμ hL (fun γ w hw => ?_) (𝓔.le_refl _ _), ?_⟩
      · show w ∈ P₀.sat (T.parts.substEnv (Subst.id Γ) γ, T.parts.val v γ)
        rw [T.parts.substEnv_id]
        exact hP _ (hQ γ hw)
      · rw [𝓔.fx_subst]
        exact hφ
    | bot hb =>
      intro v Q hQ
      exact ⟨𝓔.one, .of_bot hS fun γ w hw => hb _ (hQ γ hw), 𝓔.fx_one_le _⟩
  | @meet Γ l k μ L t M M₁ M₂ _ _ hM ih₁ ih₂ =>
    cases t <;> try exact trivial
    cases M₁ with
    | arr _ P₁ φ₁ =>
      cases M₂ with
      | arr _ P₂ φ₂ =>
        cases hM with
        | arr hP hφ =>
          intro v Q hQ
          obtain ⟨ε₁, h₁, f₁⟩ := ih₁ v (Q.and (P₁.subst v)) fun γ w hw => hw.2
          obtain ⟨ε₂, h₂, f₂⟩ := ih₂ v (Q.and (P₂.subst v)) fun γ w hw => hw.2
          refine ⟨𝓔.join ε₁ ε₂, .conseq (hS _ rfl) _ (.or (hS _ rfl) _
            (.subEffectReg (hS _ rfl) _ h₁ (𝓔.le_join_left _ _ _))
            (.subEffectReg (hS _ rfl) _ h₂ (𝓔.le_join_right _ _ _)))
            (fun γ w hw => (hP _ (hQ γ hw)).imp (fun h => ⟨hw, h⟩) fun h => ⟨hw, h⟩), ?_⟩
          rw [𝓔.fx_join_eq]
          have fb : ((𝓔.fx ε₁).both (𝓔.fx ε₂)).le (φ₁.both φ₂) :=
            ⟨fun e => ⟨f₁.1 e.1, f₂.1 e.2⟩, fun e => ⟨f₁.2.1 e.1, f₂.2.1 e.2⟩,
              fun e => ⟨f₁.2.2 e.1, f₂.2.2 e.2⟩⟩
          exact fb.trans hφ
        | bot hb =>
          intro v Q hQ
          exact ⟨𝓔.one, .of_bot hS fun γ w hw => hb _ (hQ γ hw), 𝓔.fx_one_le _⟩
  | @ex Γ l k μ L t A M M₀ _ hM ih =>
    cases t <;> try exact trivial
    cases M₀ with
    | arr _ P₀ φ₀ =>
      cases hM with
      | arr hP hφ =>
        intro v Q hQ
        obtain ⟨ε₀, h₀, f₀⟩ := ih (v.ren Ren.wk) (Q.wk.and (P₀.subst (v.ren Ren.wk)))
          fun γ w hw => hw.2
        obtain ⟨ε', hle, f'⟩ := 𝓔.wkBound (Q.wk.and (P₀.subst (v.ren Ren.wk))) ε₀
        have h₁ := CDerOnD16.subEffectReg (hS _ rfl) _ h₀ hle
        rw [CTmD16.proof_subst₁_wk] at h₁
        refine ⟨ε', .conseq (hS _ rfl) _ (.exReg (hS _ rfl) _ h₁) (fun γ w hw => ?_),
          f'.trans (f₀.trans hφ)⟩
        obtain ⟨y, hy⟩ := hP _ (hQ γ hw)
        refine ⟨y, hw, ?_⟩
        show w ∈ P₀.sat ((γ, y), T.parts.val (v.ren Ren.wk) (γ, y))
        rw [ModelD16.val_wk']
        exact hy
      | bot hb =>
        intro v Q hQ
        exact ⟨𝓔.one, .of_bot hS fun γ w hw => hb _ (hQ γ hw), 𝓔.fx_one_le _⟩

variable (hS : ∀ c, c.isGen = true → R false c) (hI : ¬ R false .roInv)
  (hE : ¬ R false .eqEffectReg) (hE' : ¬ R false .eqEffectLab)

include hS hI hE hE'

theorem CDerOnD16.proof_arr_beta {A : S.Ty} {r : CTmD16 T (A :: Γ) l .reg} {v : Tm S .pure Γ A}
    {P : CAssnD16 T Γ} {ε : 𝓔.E Γ} (h : CDerOnD16 Sg 𝓔 Ax R (.reg μ L (.app (.lam r) v) P ε)) :
    ∃ ε' : 𝓔.E Γ, CDerOnD16 Sg 𝓔 Ax R (.reg μ L (r.subst₁ v) P ε') ∧ (𝓔.fx ε').le (𝓔.fx ε) := by
  rcases h.app_inv hS hI hE hE' with hb | ⟨P', φ, hP, hφ, h₀⟩
  · exact ⟨ε, CDerOnD16.of_bot hS hb, Fx.le_refl _⟩
  · obtain ⟨ε', h', f⟩ := GenLabD16.proof_lam_beta_aux hS hE hE' (h₀.gen_lab hS hI hE hE') v P hP
    exact ⟨ε', h', f.trans hφ⟩

end Arr

section Stoup

variable {R : Bool → CRuleD16 → Prop} {Γ : Ctx S} {μ : Mode} {l k : S.LTy} {L : LTyRD16 T.parts Γ l}
  {t : CTmD16 T Γ l (.lab k)} {M : LTyRD16 T.parts Γ k}

section On

variable {R' : Bool → CRuleD16 → Prop} (H : StoupRules Sg 𝓔 Ax R') (hsub : ∀ b c, R b c → R' b c)

include H hsub

theorem GenLabD16.proof_slet_beta_aux (hI : ¬ R false .roInv)
    (h : GenLabD16 Sg Ax R (CDerOnD16 Sg 𝓔 Ax R) μ L t M) : SletBetaD16 Sg 𝓔 Ax R' μ L t M := by
  have g := H.gen
  induction h with
  | @rule Γ l k μ μ₀ L L₀ t M M₀ c hR hc hs hμ hL hM =>
    cases t <;> try exact trivial
    obtain ⟨M', h₁, h₂⟩ := CStepD16.sletLab_inv hc hs
    have h' := CDerOnD16.ssubstOn_lab_of_noRoInv H hsub hI h₂ (Mode.Below.refl _) (h₁.mono hsub)
    exact .subLab (g _ rfl) _ (.narrowLab (g _ rfl) _ (h'.toMode_lab (g _ rfl) hμ) hL) hM
  | @meet Γ l k μ L t M M₁ M₂ _ _ hM ih₁ ih₂ =>
    cases t <;> try exact trivial
    exact .subLab (g _ rfl) _ (.meet (g _ rfl) _ ih₁ ih₂) hM
  | @ex Γ l k μ L t A M M₀ hg hM ih =>
    cases t <;> try exact trivial
    rename_i m t₀ s
    have ih' : CDerOnD16 Sg 𝓔 Ax R' (.lab μ L.wk (s.wk.ssubst t₀.wk) M₀) := ih
    rw [← CTmD16.ssubst_wk] at ih'
    exact .subLab (g _ rfl) _ (.exLab (g _ rfl) _ ih') hM

theorem GenLabD16.proof_fix_beta_aux (hp : R' false .pair) (hI : ¬ R false .roInv)
    (h : GenLabD16 Sg Ax R (CDerOnD16 Sg 𝓔 Ax R) μ L t M) : FixBetaD16 Sg 𝓔 Ax R' L t M := by
  have g := H.gen
  induction h with
  | @rule Γ l k μ μ₀ L L₀ t M M₀ c hR hc hs hμ hL hM =>
    cases t <;> try exact trivial
    rename_i k₀ s t₀
    cases hs with
    | fix h h' =>
      have hq : CDerOnD16 Sg 𝓔 Ax R' (.lab .part L₀ (.pair s (.fix s t₀)) (.prod _ M₀)) :=
        .pair hp .part (h.mono hsub) (.fix (hsub _ _ hR) (h.mono hsub) (h'.mono hsub))
      have hu := CDerOnD16.ssubstOn_lab_of_noRoInv H hsub hI h' (Mode.Below.refl _) hq
      exact .subLab (g _ rfl) _ (.narrowLab (g _ rfl) _ hu hL) hM
    | fixTotal ρ hρ hwf h h' =>
      rename_i O M₁ K
      have hfix : CDerOnD16 Sg 𝓔 Ax R' (.lab .part L₀ (.fix s t₀) M₁.ex) :=
        .forgetLab (g _ rfl) (.fixTotal (hsub _ _ hR) ρ hρ hwf (h.mono hsub) (h'.mono hsub))
      have hfw : CDerOnD16 Sg 𝓔 Ax R' (.lab .part L₀.wk (CTmD16.fix s t₀).wk (M₁.ex.wk (A := O))) :=
        H.wk hfix O
      have hsw : CDerOnD16 Sg 𝓔 Ax R' (.lab .part (L₀.wk (A := O)) s.wk K.wk) :=
        H.wk (.forgetLab (g _ rfl) (h.mono hsub)) O
      have hq : CDerOnD16 Sg 𝓔 Ax R' (.lab .part (L₀.wk (A := O)) (.pair s.wk (CTmD16.fix s t₀).wk)
          (.prod K.wk (M₁.lower ρ hρ))) :=
        .pair hp .part hsw (.subLab (g _ rfl) _ hfw (SubDD16.ex_wk_lower ρ hρ M₁))
      have hu := CDerOnD16.ssubstOn_lab_of_noRoInv H hsub hI h' (μ' := .part) (fun e => nomatch e) hq
      have e : (t₀.ssubst (.pair s (.fix s t₀))).wk (A := O) =
          t₀.wk.ssubst (.pair s.wk (CTmD16.fix s t₀).wk) := CTmD16.ssubst_wk t₀ _
      rw [← e] at hu
      exact .subLab (g _ rfl) _ (.narrowLab (g _ rfl) _ (.exLab (g _ rfl) _ hu) hL) hM
    | _ => exact absurd hc (by decide)
  | @meet Γ l k μ L t M M₁ M₂ _ _ hM ih₁ ih₂ =>
    cases t <;> try exact trivial
    exact .subLab (g _ rfl) _ (.meet (g _ rfl) _ ih₁ ih₂) hM
  | @ex Γ l k μ L t A M M₀ hg hM ih =>
    cases t <;> try exact trivial
    rename_i k₀ s t₀
    have ih' : CDerOnD16 Sg 𝓔 Ax R' (.lab .part L.wk
        (t₀.wk.ssubst (.pair s.wk (CTmD16.fix s t₀).wk)) M₀) := ih
    have e : (t₀.ssubst (.pair s (.fix s t₀))).wk (A := A) =
        t₀.wk.ssubst (.pair s.wk (CTmD16.fix s t₀).wk) := CTmD16.ssubst_wk t₀ _
    rw [← e] at ih'
    exact .subLab (g _ rfl) _ (.exLab (g _ rfl) _ ih') hM

end On

end Stoup

end Ref

end SSA
