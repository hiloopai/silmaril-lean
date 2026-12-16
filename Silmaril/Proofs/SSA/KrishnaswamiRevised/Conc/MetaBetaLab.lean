module

public import Silmaril.SSA.KrishnaswamiRevised.Conc.MetaBetaLab.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/MetaBetaLab.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {𝓔 : CEffAlgRev T} {Sg : Specs I} {Ax : CAx T}

section Inv

variable {R : CRuleRev → Prop} {Γ : Ctx S} {μ : Mode} {l k : S.LTy} {L : LTyR T.parts Γ l}
  {t : CTm T Γ l (.lab k)} {M : LTyR T.parts Γ k}

theorem GenLabRev.proof_fst_inv_aux (hS : ∀ c, c.isGen = true → R c)
    (h : GenLabRev Sg Ax R (CDerOnRev Sg 𝓔 Ax R) μ L t M) : FstInvRev Sg 𝓔 Ax R μ L t M := by
  induction h with
  | @rule Γ l k μ μ₀ L L₀ t M M₀ c hR hc hs hμ hL hM =>
    cases t <;> try exact trivial
    obtain ⟨M₂, h⟩ := CStepRev.fst_inv hc hs
    exact ⟨M₂, h.block_lab hS hμ hL (.prod hM (SubDRev.refl _))⟩
  | @meet Γ l k μ L t M M₁ M₂ _ _ hM ih₁ ih₂ =>
    cases t <;> try exact trivial
    obtain ⟨N₁, h₁⟩ := ih₁
    obtain ⟨N₂, h₂⟩ := ih₂
    exact ⟨N₁.meet N₂, .subLab (hS _ rfl) _ (.meet (hS _ rfl) _ h₁ h₂)
      (.prod hM (SubDRev.refl _))⟩
  | @ex Γ l k μ L t A M M₀ _ hM ih =>
    cases t <;> try exact trivial
    obtain ⟨N, h⟩ := ih
    exact ⟨N.ex, .subLab (hS _ rfl) _ (.exLab (hS _ rfl) _ h) (.prod hM (SubDRev.refl _))⟩

theorem GenLabRev.proof_snd_inv_aux (hS : ∀ c, c.isGen = true → R c)
    (h : GenLabRev Sg Ax R (CDerOnRev Sg 𝓔 Ax R) μ L t M) : SndInvRev Sg 𝓔 Ax R μ L t M := by
  induction h with
  | @rule Γ l k μ μ₀ L L₀ t M M₀ c hR hc hs hμ hL hM =>
    cases t <;> try exact trivial
    obtain ⟨M₁, h⟩ := CStepRev.snd_inv hc hs
    exact ⟨M₁, h.block_lab hS hμ hL (.prod (SubDRev.refl _) hM)⟩
  | @meet Γ l k μ L t M M₁ M₂ _ _ hM ih₁ ih₂ =>
    cases t <;> try exact trivial
    obtain ⟨N₁, h₁⟩ := ih₁
    obtain ⟨N₂, h₂⟩ := ih₂
    exact ⟨N₁.meet N₂, .subLab (hS _ rfl) _ (.meet (hS _ rfl) _ h₁ h₂)
      (.prod (SubDRev.refl _) hM)⟩
  | @ex Γ l k μ L t A M M₀ _ hM ih =>
    cases t <;> try exact trivial
    obtain ⟨N, h⟩ := ih
    exact ⟨N.ex, .subLab (hS _ rfl) _ (.exLab (hS _ rfl) _ h) (.prod (SubDRev.refl _) hM)⟩

theorem GenLabRev.proof_pair_inv_aux (hS : ∀ c, c.isGen = true → R c)
    (h : GenLabRev Sg Ax R (CDerOnRev Sg 𝓔 Ax R) μ L t M) : PairInvRev Sg 𝓔 Ax R μ L t M := by
  induction h with
  | @rule Γ l k μ μ₀ L L₀ t M M₀ c hR hc hs hμ hL hM =>
    cases t <;> try exact trivial
    obtain ⟨M₁, M₂, rfl, h₁, h₂⟩ := CStepRev.pair_inv hc hs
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

section Arr

variable {R : CRuleRev → Prop} {Γ : Ctx S} {μ : Mode} {l k : S.LTy} {L : LTyR T.parts Γ l}
  {t : CTm T Γ l (.lab k)} {M : LTyR T.parts Γ k}

theorem GenLabRev.proof_lam_beta_aux (hS : ∀ c, c.isGen = true → R c) (hE : ¬ R .eqEffectReg)
    (hE' : ¬ R .eqEffectLab) (hB : 𝓔.WkBound)
    (h : GenLabRev Sg Ax R (CDerOnRev Sg 𝓔 Ax R) μ L t M) : LamBetaRev Sg 𝓔 Ax R μ L t M := by
  induction h with
  | @rule Γ l k μ μ₀ L L₀ t M M₀ c hR hc hs hμ hL hM =>
    cases t <;> try exact trivial
    obtain ⟨P₀, ε₀, rfl, h₀⟩ := CStepRev.lam_inv hc hs
    cases hM with
    | arr hP hφ =>
      intro v Q hQ
      have h₁ := h₀.subst_typing (hS _ rfl) hE hE' trivial ((Subst.id Γ).cons v)
      simp only [CJudgRev.subst] at h₁
      rw [LTyR.substS_wk_cons, LTyR.substS_id] at h₁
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
        obtain ⟨ε', hle, f'⟩ := hB (Q.wk.and (P₀.subst (v.ren Ren.wk))) ε₀
        have h₁ := CDerOnRev.subEffectReg (hS _ rfl) _ h₀ hle
        rw [CTm.subst₁_wk] at h₁
        refine ⟨ε', .conseq (hS _ rfl) _ (.exReg (hS _ rfl) _ h₁) (fun γ w hw => ?_),
          f'.trans (f₀.trans hφ)⟩
        obtain ⟨y, hy⟩ := hP _ (hQ γ hw)
        refine ⟨y, hw, ?_⟩
        show w ∈ P₀.sat ((γ, y), T.parts.val (v.ren Ren.wk) (γ, y))
        rw [Model.val_wk']
        exact hy
      | bot hb =>
        intro v Q hQ
        exact ⟨𝓔.one, .of_bot hS fun γ w hw => hb _ (hQ γ hw), 𝓔.fx_one_le _⟩

variable (hS : ∀ c, c.isGen = true → R c) (hI : ¬ R .roInv) (hE : ¬ R .eqEffectReg)
  (hE' : ¬ R .eqEffectLab) (hB : 𝓔.WkBound)

include hS hI hE hE' hB

theorem CDerOnRev.proof_arr_beta {A : S.Ty} {r : CTm T (A :: Γ) l .reg} {v : Tm S .pure Γ A}
    {P : CAssn T Γ} {ε : 𝓔.E Γ} (h : CDerOnRev Sg 𝓔 Ax R (.reg μ L (.app (.lam r) v) P ε)) :
    ∃ ε' : 𝓔.E Γ, CDerOnRev Sg 𝓔 Ax R (.reg μ L (r.subst₁ v) P ε') ∧ (𝓔.fx ε').le (𝓔.fx ε) := by
  rcases h.app_inv hS hI hE hE' with hb | ⟨P', φ, hP, hφ, h₀⟩
  · exact ⟨ε, CDerOnRev.of_bot hS hb, Fx.le_refl _⟩
  · obtain ⟨ε', h', f⟩ := GenLabRev.proof_lam_beta_aux hS hE hE' hB (h₀.gen_lab hS hI hE hE') v P hP
    exact ⟨ε', h', f.trans hφ⟩

end Arr

section Stoup

variable {R : CRuleRev → Prop} {Γ : Ctx S} {μ : Mode} {l k : S.LTy} {L : LTyR T.parts Γ l}
  {t : CTm T Γ l (.lab k)} {M : LTyR T.parts Γ k}

theorem GenLabRev.proof_slet_beta_aux (hlaw : CLawRev.SubstClosed 𝓔 Ax) (hI : ¬ R .roInv)
    (h : GenLabRev Sg Ax R (CDerOnRev Sg 𝓔 Ax R) μ L t M) : SletBetaRev Sg 𝓔 Ax μ L t M := by
  induction h with
  | @rule Γ l k μ μ₀ L L₀ t M M₀ c hR hc hs hμ hL hM =>
    cases t <;> try exact trivial
    obtain ⟨M', h₁, h₂⟩ := CStepRev.sletLab_inv hc hs
    have h' := CDerOnRev.ssubst_lab_of_noRoInv hlaw (fun c hc e => hI (e ▸ hc)) h₂
      (Mode.Below.refl _) h₁.toCDer
    exact .subLab _ (.narrowLab _ (h'.toMode_lab hμ) hL) hM
  | @meet Γ l k μ L t M M₁ M₂ _ _ hM ih₁ ih₂ =>
    cases t <;> try exact trivial
    exact .subLab _ (.meet _ ih₁ ih₂) hM
  | @ex Γ l k μ L t A M M₀ hg hM ih =>
    cases t <;> try exact trivial
    rename_i m t₀ s
    have ih' : CDerRev Sg 𝓔 Ax (.lab μ L.wk (s.wk.ssubst t₀.wk) M₀) := ih
    rw [← CTm.ssubst_wk] at ih'
    exact .subLab _ (.exLab _ ih') hM

theorem GenLabRev.proof_fix_beta_aux (hlaw : CLawRev.SubstClosed 𝓔 Ax)
    (hS : ∀ c, c.isGen = true → R c) (hI : ¬ R .roInv) (hE : ¬ R .eqEffectReg)
    (hE' : ¬ R .eqEffectLab) (h : GenLabRev Sg Ax R (CDerOnRev Sg 𝓔 Ax R) μ L t M) :
    FixBetaRev Sg 𝓔 Ax L t M := by
  have hno : ∀ c, R c → c ≠ .roInv := fun c hc e => hI (e ▸ hc)
  induction h with
  | @rule Γ l k μ μ₀ L L₀ t M M₀ c hR hc hs hμ hL hM =>
    cases t <;> try exact trivial
    rename_i k₀ s t₀
    cases hs with
    | fix h h' =>
      have hp : CDerRev Sg 𝓔 Ax (.lab .part L₀ (.pair s (.fix s t₀)) (.prod _ M₀)) :=
        .pair .part h.toCDer (.fix h.toCDer h'.toCDer)
      have hu := CDerOnRev.ssubst_lab_of_noRoInv hlaw hno h' (Mode.Below.refl _) hp
      exact .subLab _ (.narrowLab _ hu hL) hM
    | fixTotal ρ hρ hwf h h' =>
      rename_i O M₁ K
      have hfix : CDerOnRev Sg 𝓔 Ax R (.lab .part L₀ (.fix s t₀) M₁.ex) :=
        .forgetLab (hS _ rfl) (.fixTotal hR ρ hρ hwf h h')
      have hfw : CDerOnRev Sg 𝓔 Ax R (.lab .part L₀.wk (CTm.fix s t₀).wk (M₁.ex.wk (A := O))) :=
        hfix.wk_typing (hS _ rfl) hE hE' trivial O
      have hsw : CDerOnRev Sg 𝓔 Ax R (.lab .part (L₀.wk (A := O)) s.wk K.wk) :=
        (CDerOnRev.forgetLab (hS _ rfl) h).wk_typing (hS _ rfl) hE hE' trivial O
      have hp : CDerRev Sg 𝓔 Ax (.lab .part (L₀.wk (A := O)) (.pair s.wk (CTm.fix s t₀).wk)
          (.prod K.wk (M₁.lower ρ hρ))) :=
        .pair .part hsw.toCDer (.subLab _ hfw.toCDer (SubDRev.ex_wk_lower ρ hρ M₁))
      have hu := CDerOnRev.ssubst_lab_of_noRoInv hlaw hno h' (μ' := .part) (fun e => nomatch e) hp
      have e : (t₀.ssubst (.pair s (.fix s t₀))).wk (A := O) =
          t₀.wk.ssubst (.pair s.wk (CTm.fix s t₀).wk) := CTm.ssubst_wk t₀ _
      rw [← e] at hu
      exact .subLab _ (.narrowLab _ (.exLab _ hu) hL) hM
    | _ => exact absurd hc (by decide)
  | @meet Γ l k μ L t M M₁ M₂ _ _ hM ih₁ ih₂ =>
    cases t <;> try exact trivial
    exact .subLab _ (.meet _ ih₁ ih₂) hM
  | @ex Γ l k μ L t A M M₀ hg hM ih =>
    cases t <;> try exact trivial
    rename_i k₀ s t₀
    have ih' : CDerRev Sg 𝓔 Ax (.lab .part L.wk
        (t₀.wk.ssubst (.pair s.wk (CTm.fix s t₀).wk)) M₀) := ih
    have e : (t₀.ssubst (.pair s (.fix s t₀))).wk (A := A) =
        t₀.wk.ssubst (.pair s.wk (CTm.fix s t₀).wk) := CTm.ssubst_wk t₀ _
    rw [← e] at ih'
    exact .subLab _ (.exLab _ ih') hM

end Stoup

end Ref

end SSA
