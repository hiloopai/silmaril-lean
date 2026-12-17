module

public import Silmaril.SSA.KrishnaswamiEqEffect.Generic.Calculus.Conc.MetaBetaLab.Defs

/-!
Neel Krishnaswami, *ssa-v2*, `lean/SSA/Generic/Calculus/Conc/MetaBetaLab.lean`
at `a743ddf418004dd17b504a146be59e99a84b64d5`. See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.Va743ddf4

open _root_.SSA.Designated _root_.SSA.Designated.Ref
open _root_.SSA.Ref (CRuleD16)
open Nom SepAlg
open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Interpretation 𝔸 𝒟 W} {T : ThrModel I 𝒩} {𝓔 : CEffAlg T} {𝒪 : Specified.Ref.OpSpecs T} {Ax : CAx T}

section Inv

variable {R : Bool → CRuleD16 → Prop} {Γ : Ctx S} {ξ : Comp Γ} {μ : Mode} {l k : S.LTy}
  {L : LTyR T.parts Γ l}
  {t : CTm T Γ ξ l (.lab k)} {M : LTyR T.parts Γ k}

theorem GenLab.proof_fst_inv_aux (hS : ∀ c, c.isGen = true → R false c)
    (h : GenLab 𝒪 Ax R (CDerOn 𝒪 𝓔 Ax R) μ L t M) : FstInv 𝒪 𝓔 Ax R μ L t M := by
  induction h with
  | @rule Γ ξ l k μ μ₀ L L₀ t M M₀ c hR hc hs hμ hL hM =>
    cases t <;> try exact trivial
    obtain ⟨M₂, h⟩ := CStep.fst_inv hc hs
    exact ⟨M₂, h.block_lab hS hμ hL (.prod hM (SubD.refl _))⟩
  | @meet Γ ξ l k μ L t M M₁ M₂ _ _ hM ih₁ ih₂ =>
    cases t <;> try exact trivial
    obtain ⟨N₁, h₁⟩ := ih₁
    obtain ⟨N₂, h₂⟩ := ih₂
    exact ⟨N₁.meet N₂, .subLab (hS _ rfl) _ (.meet (hS _ rfl) _ h₁ h₂)
      (.prod hM (SubD.refl _))⟩
  | @ex Γ ξ l k μ L t A M M₀ _ hM ih =>
    cases t <;> try exact trivial
    obtain ⟨N, h⟩ := ih
    exact ⟨N.ex, .subLab (hS _ rfl) _ (.exLab (hS _ rfl) _ h) (.prod hM (SubD.refl _))⟩

theorem GenLab.proof_snd_inv_aux (hS : ∀ c, c.isGen = true → R false c)
    (h : GenLab 𝒪 Ax R (CDerOn 𝒪 𝓔 Ax R) μ L t M) : SndInv 𝒪 𝓔 Ax R μ L t M := by
  induction h with
  | @rule Γ ξ l k μ μ₀ L L₀ t M M₀ c hR hc hs hμ hL hM =>
    cases t <;> try exact trivial
    obtain ⟨M₁, h⟩ := CStep.snd_inv hc hs
    exact ⟨M₁, h.block_lab hS hμ hL (.prod (SubD.refl _) hM)⟩
  | @meet Γ ξ l k μ L t M M₁ M₂ _ _ hM ih₁ ih₂ =>
    cases t <;> try exact trivial
    obtain ⟨N₁, h₁⟩ := ih₁
    obtain ⟨N₂, h₂⟩ := ih₂
    exact ⟨N₁.meet N₂, .subLab (hS _ rfl) _ (.meet (hS _ rfl) _ h₁ h₂)
      (.prod (SubD.refl _) hM)⟩
  | @ex Γ ξ l k μ L t A M M₀ _ hM ih =>
    cases t <;> try exact trivial
    obtain ⟨N, h⟩ := ih
    exact ⟨N.ex, .subLab (hS _ rfl) _ (.exLab (hS _ rfl) _ h) (.prod (SubD.refl _) hM)⟩

theorem GenLab.proof_pair_inv_aux (hS : ∀ c, c.isGen = true → R false c)
    (h : GenLab 𝒪 Ax R (CDerOn 𝒪 𝓔 Ax R) μ L t M) : PairInv 𝒪 𝓔 Ax R μ L t M := by
  induction h with
  | @rule Γ ξ l k μ μ₀ L L₀ t M M₀ c hR hc hs hμ hL hM =>
    cases t <;> try exact trivial
    obtain ⟨M₁, M₂, rfl, h₁, h₂⟩ := CStep.pair_inv hc hs
    cases hM with
    | prod hM₁ hM₂ => exact ⟨h₁.block_lab hS hμ hL hM₁, h₂.block_lab hS hμ hL hM₂⟩
  | @meet Γ ξ l k μ L t M M₁ M₂ _ _ hM ih₁ ih₂ =>
    cases t <;> try exact trivial
    cases M₁ with
    | prod A₁ B₁ =>
      cases M₂ with
      | prod A₂ B₂ =>
        cases hM with
        | prod hA hB =>
          exact ⟨.subLab (hS _ rfl) _ (.meet (hS _ rfl) _ ih₁.1 ih₂.1) hA,
            .subLab (hS _ rfl) _ (.meet (hS _ rfl) _ ih₁.2 ih₂.2) hB⟩
  | @ex Γ ξ l k μ L t A M M₀ _ hM ih =>
    cases t <;> try exact trivial
    cases M₀ with
    | prod A₀ B₀ =>
      cases hM with
      | prod hA hB =>
        exact ⟨.subLab (hS _ rfl) _ (.exLab (hS _ rfl) _ ih.1) hA,
          .subLab (hS _ rfl) _ (.exLab (hS _ rfl) _ ih.2) hB⟩

variable (hS : ∀ c, c.isGen = true → R false c) (hI : ¬ R false .roInv)
  (hE : ∀ b, ¬ R b .eqEffectReg) (hE' : ∀ b, ¬ R b .eqEffectLab)

include hS hI hE hE'

theorem CDerOn.proof_fst_inv {k' : S.LTy} {u : CTm T Γ ξ l (.lab (.prod k k'))}
    (h : CDerOn 𝒪 𝓔 Ax R (.lab μ L (.fst u) M)) :
    ∃ M₂ : LTyR T.parts Γ k', CDerOn 𝒪 𝓔 Ax R (.lab μ L u (.prod M M₂)) :=
  GenLab.proof_fst_inv_aux hS (h.gen_lab hS hI hE hE')

theorem CDerOn.proof_snd_inv {k' : S.LTy} {u : CTm T Γ ξ l (.lab (.prod k' k))}
    (h : CDerOn 𝒪 𝓔 Ax R (.lab μ L (.snd u) M)) :
    ∃ M₁ : LTyR T.parts Γ k', CDerOn 𝒪 𝓔 Ax R (.lab μ L u (.prod M₁ M)) :=
  GenLab.proof_snd_inv_aux hS (h.gen_lab hS hI hE hE')

theorem CDerOn.proof_pair_inv {k' : S.LTy} {s : CTm T Γ ξ l (.lab k')} {M₂ : LTyR T.parts Γ k'}
    (h : CDerOn 𝒪 𝓔 Ax R (.lab μ L (.pair t s) (.prod M M₂))) :
    CDerOn 𝒪 𝓔 Ax R (.lab μ L t M) ∧ CDerOn 𝒪 𝓔 Ax R (.lab μ L s M₂) :=
  GenLab.proof_pair_inv_aux hS (h.gen_lab hS hI hE hE')

end Inv

section Arr

variable {R : Bool → CRuleD16 → Prop} {Γ : Ctx S} {ξ : Comp Γ} {μ : Mode} {l k : S.LTy}
  {L : LTyR T.parts Γ l}
  {t : CTm T Γ ξ l (.lab k)} {M : LTyR T.parts Γ k}

theorem GenLab.proof_lam_beta_aux (hS : ∀ c, c.isGen = true → R false c) (hE : ∀ b, ¬ R b .eqEffectReg)
    (hE' : ∀ b, ¬ R b .eqEffectLab)
    (h : GenLab 𝒪 Ax R (CDerOn 𝒪 𝓔 Ax R) μ L t M) : LamBeta 𝒪 𝓔 Ax R μ L t M := by
  induction h with
  | @rule Γ ξ l k μ μ₀ L L₀ t M M₀ c hR hc hs hμ hL hM =>
    cases t <;> try exact trivial
    obtain ⟨P₀, ε₀, rfl, h₀⟩ := CStep.lam_inv hc hs
    cases hM with
    | arr hP hφ =>
      intro v Q hQ
      have h₁ := h₀.subst_typing (hS _ rfl) hE hE' trivial (MSubst.one v)
      simp only [Vff77e904.Ref.CJudg.subst] at h₁
      erw [LTyR.substS_wk_cons, LTyR.substS_id] at h₁
      refine ⟨_, h₁.block_reg hS hμ hL (fun γ w hw => ?_) (𝓔.le_refl _ _), ?_⟩
      · show w ∈ P₀.sat (T.parts.substEnv (Subst.id Γ) γ, T.parts.val v.lg γ)
        rw [T.parts.substEnv_id]
        exact hP _ (hQ γ hw)
      · rw [𝓔.fx_subst]
        exact hφ
    | bot hb =>
      intro v Q hQ
      exact ⟨𝓔.one, .of_bot hS fun γ w hw => hb _ (hQ γ hw), 𝓔.fx_one_le _⟩
  | @meet Γ ξ l k μ L t M M₁ M₂ _ _ hM ih₁ ih₂ =>
    cases t <;> try exact trivial
    cases M₁ with
    | arr _ P₁ φ₁ =>
      cases M₂ with
      | arr _ P₂ φ₂ =>
        cases hM with
        | arr hP hφ =>
          intro v Q hQ
          obtain ⟨ε₁, h₁, f₁⟩ := ih₁ v (Q.and (P₁.subst v.lg)) fun γ w hw => hw.2
          obtain ⟨ε₂, h₂, f₂⟩ := ih₂ v (Q.and (P₂.subst v.lg)) fun γ w hw => hw.2
          refine ⟨𝓔.join ε₁ ε₂, .conseq (hS _ rfl) _ (.or (hS _ rfl) _
            (.subEffectReg (hS _ rfl) _ h₁ (𝓔.le_join_left _ _ _))
            (.subEffectReg (hS _ rfl) _ h₂ (𝓔.le_join_right _ _ _)))
            (fun γ w hw => (hP _ (hQ γ hw)).imp (fun h => ⟨hw, h⟩) fun h => ⟨hw, h⟩), ?_⟩
          rw [CEffAlg.fx_join_eq 𝓔]
          have fb : ((𝓔.fx ε₁).both (𝓔.fx ε₂)).le (φ₁.both φ₂) :=
            ⟨fun e => ⟨f₁.1 e.1, f₂.1 e.2⟩, fun e => ⟨f₁.2.1 e.1, f₂.2.1 e.2⟩,
              fun e => ⟨f₁.2.2 e.1, f₂.2.2 e.2⟩⟩
          exact fb.trans hφ
        | bot hb =>
          intro v Q hQ
          exact ⟨𝓔.one, .of_bot hS fun γ w hw => hb _ (hQ γ hw), 𝓔.fx_one_le _⟩
  | @ex Γ ξ l k μ L t A M M₀ _ hM ih =>
    cases t <;> try exact trivial
    cases M₀ with
    | arr _ P₀ φ₀ =>
      cases hM with
      | arr hP hφ =>
        intro v Q hQ
        obtain ⟨ε₀, h₀, f₀⟩ := ih v
          (Q.wk.and (P₀.subst (Tm.lg (c := ξ.g (A := A)) v))) fun γ w hw => hw.2
        obtain ⟨ε', hle, f'⟩ :=
          𝓔.wkBound (Q.wk.and (P₀.subst (Tm.lg (c := ξ.g (A := A)) v))) ε₀
        have h₁ := CDerOn.subEffectReg (hS _ rfl) _ h₀ hle
        rw [CTm.subst₁_wkG] at h₁
        refine ⟨ε', .conseq (hS _ rfl) _ (.exReg (hS _ rfl) _ h₁) (fun γ w hw => ?_),
          f'.trans (f₀.trans hφ)⟩
        obtain ⟨y, hy⟩ := hP _ (hQ γ hw)
        refine ⟨y, hw, ?_⟩
        show w ∈ P₀.sat ((γ, y), T.parts.val (Tm.lg (c := ξ.g (A := A)) v) (γ, y))
        rw [T.parts.val_lg_wkG]
        exact hy
      | bot hb =>
        intro v Q hQ
        exact ⟨𝓔.one, .of_bot hS fun γ w hw => hb _ (hQ γ hw), 𝓔.fx_one_le _⟩

variable (hS : ∀ c, c.isGen = true → R false c) (hI : ¬ R false .roInv)
  (hE : ∀ b, ¬ R b .eqEffectReg) (hE' : ∀ b, ¬ R b .eqEffectLab)

include hS hI hE hE'

theorem CDerOn.proof_arr_beta {A : S.Ty} {r : CTm T (A :: Γ) ξ.c l .reg} {v : Tm S .pure ξ.ctx A}
    {P : CAssn T Γ} {ε : 𝓔.E Γ} (h : CDerOn 𝒪 𝓔 Ax R (.reg μ L (.app (.lam r) v) P ε)) :
    ∃ ε' : 𝓔.E Γ, CDerOn 𝒪 𝓔 Ax R (.reg μ L (r.subst₁ v) P ε') ∧ (𝓔.fx ε').le (𝓔.fx ε) := by
  rcases h.app_inv hS hI hE hE' with hb | ⟨P', φ, hP, hφ, h₀⟩
  · exact ⟨ε, CDerOn.of_bot hS hb, Fx.le_refl _⟩
  · obtain ⟨ε', h', f⟩ := GenLab.proof_lam_beta_aux hS hE hE' (h₀.gen_lab hS hI hE hE') v P hP
    exact ⟨ε', h', f.trans hφ⟩

end Arr

section Stoup

variable {R : Bool → CRuleD16 → Prop} {Γ : Ctx S} {ξ : Comp Γ} {μ : Mode} {l k : S.LTy}
  {L : LTyR T.parts Γ l}
  {t : CTm T Γ ξ l (.lab k)} {M : LTyR T.parts Γ k}

section On

variable {R' : Bool → CRuleD16 → Prop} (H : StoupRules 𝒪 𝓔 Ax R') (hsub : ∀ b c, R b c → R' b c)

include H hsub

theorem GenLab.proof_slet_beta_aux (hI : ¬ R false .roInv)
    (h : GenLab 𝒪 Ax R (CDerOn 𝒪 𝓔 Ax R) μ L t M) : SletBeta 𝒪 𝓔 Ax R' μ L t M := by
  have g := H.gen
  induction h with
  | @rule Γ ξ l k μ μ₀ L L₀ t M M₀ c hR hc hs hμ hL hM =>
    cases t <;> try exact trivial
    obtain ⟨M', h₁, h₂⟩ := CStep.sletLab_inv hc hs
    have h' := CDerOn.ssubstOn_lab_of_noRoInv H hsub hI h₂ (Mode.Below.refl _) (h₁.mono hsub)
    exact .subLab (g _ rfl) _ (.narrowLab (g _ rfl) _ (h'.toMode_lab (g _ rfl) hμ) hL) hM
  | @meet Γ ξ l k μ L t M M₁ M₂ _ _ hM ih₁ ih₂ =>
    cases t <;> try exact trivial
    exact .subLab (g _ rfl) _ (.meet (g _ rfl) _ ih₁ ih₂) hM
  | @ex Γ ξ l k μ L t A M M₀ hg hM ih =>
    cases t <;> try exact trivial
    rename_i m t₀ s
    have ih' : CDerOn 𝒪 𝓔 Ax R' (.lab μ L.wk (s.wkG.ssubst t₀.wkG) M₀) := ih
    rw [← CTm.ssubst_wkG] at ih'
    exact .subLab (g _ rfl) _ (.exLab (g _ rfl) _ ih') hM

theorem GenLab.proof_fix_beta_aux (hp : R' false .pair) (hI : ¬ R false .roInv)
    (h : GenLab 𝒪 Ax R (CDerOn 𝒪 𝓔 Ax R) μ L t M) : FixBeta 𝒪 𝓔 Ax R' L t M := by
  have g := H.gen
  induction h with
  | @rule Γ ξ l k μ μ₀ L L₀ t M M₀ c hR hc hs hμ hL hM =>
    cases t <;> try exact trivial
    rename_i k₀ s t₀
    cases hs with
    | fix h h' =>
      have hq : CDerOn 𝒪 𝓔 Ax R' (.lab .part L₀ (.pair s (.fix s t₀)) (.prod _ M₀)) :=
        .pair hp .part (h.mono hsub) (.fix (hsub _ _ hR) (h.mono hsub) (h'.mono hsub))
      have hu := CDerOn.ssubstOn_lab_of_noRoInv H hsub hI h' (Mode.Below.refl _) hq
      exact .subLab (g _ rfl) _ (.narrowLab (g _ rfl) _ hu hL) hM
    | fixTotal ρ hρ hwf h h' =>
      rename_i O M₁ K
      have hfix : CDerOn 𝒪 𝓔 Ax R' (.lab .part L₀ (.fix s t₀) M₁.ex) :=
        .forgetLab (g _ rfl) (.fixTotal (hsub _ _ hR) ρ hρ hwf (h.mono hsub) (h'.mono hsub))
      have hfw : CDerOn 𝒪 𝓔 Ax R' (.lab .part L₀.wk (CTm.fix s t₀).wkG (M₁.ex.wk (A := O))) :=
        H.wkG hfix O
      have hsw : CDerOn 𝒪 𝓔 Ax R' (.lab .part (L₀.wk (A := O)) s.wkG K.wk) :=
        H.wkG (.forgetLab (g _ rfl) (h.mono hsub)) O
      have hq : CDerOn 𝒪 𝓔 Ax R' (.lab .part (L₀.wk (A := O)) (.pair s.wkG (CTm.fix s t₀).wkG)
          (.prod K.wk (M₁.lower ρ hρ))) :=
        .pair hp .part hsw (.subLab (g _ rfl) _ hfw (SubD.ex_wk_lower ρ hρ M₁))
      have hu := CDerOn.ssubstOn_lab_of_noRoInv H hsub hI h' (μ' := .part) (fun e => nomatch e) hq
      have e : (t₀.ssubst (.pair s (.fix s t₀))).wkG (A := O) =
          t₀.wkG.ssubst (.pair s.wkG (CTm.fix s t₀).wkG) := CTm.ssubst_wkG t₀ _
      rw [← e] at hu
      exact .subLab (g _ rfl) _ (.narrowLab (g _ rfl) _ (.exLab (g _ rfl) _ hu) hL) hM
    | _ => exact absurd hc (by decide)
  | @meet Γ ξ l k μ L t M M₁ M₂ _ _ hM ih₁ ih₂ =>
    cases t <;> try exact trivial
    exact .subLab (g _ rfl) _ (.meet (g _ rfl) _ ih₁ ih₂) hM
  | @ex Γ ξ l k μ L t A M M₀ hg hM ih =>
    cases t <;> try exact trivial
    rename_i k₀ s t₀
    have ih' : CDerOn 𝒪 𝓔 Ax R' (.lab .part L.wk
        (t₀.wkG.ssubst (.pair s.wkG (CTm.fix s t₀).wkG)) M₀) := ih
    have e : (t₀.ssubst (.pair s (.fix s t₀))).wkG (A := A) =
        t₀.wkG.ssubst (.pair s.wkG (CTm.fix s t₀).wkG) := CTm.ssubst_wkG t₀ _
    rw [← e] at ih'
    exact .subLab (g _ rfl) _ (.exLab (g _ rfl) _ ih') hM

end On

end Stoup

end Ref

end SSA.Va743ddf4
