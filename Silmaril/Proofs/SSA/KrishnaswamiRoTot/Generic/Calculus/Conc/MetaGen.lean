module

public import Silmaril.SSA.KrishnaswamiRoTot.Generic.Calculus.Conc.MetaGen.Defs

/-!
Neel Krishnaswami, *ssa-v2*, `lean/SSA/Generic/Calculus/Conc/MetaGen.lean`
at `029ee33c7f2a022ced9aab709519aa7b191b8c63`. See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.V029ee33c

open _root_.SSA.Designated _root_.SSA.Designated.Ref
open Nom SepAlg
open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Interpretation 𝔸 𝒟 W} {Γ : Ctx S} {ξ : Comp Γ}

variable {T : ThrModel I 𝒩} {𝓔 : CEffAlg T} {𝒪 : Specified.Ref.OpSpecs T} {Ax : CAx T}

theorem CDerOn.proof_block_reg {R : Bool → CRule → Prop} (hS : ∀ c, c.isGen = true → R false c)
    {μ μ₀ : Mode}
    {l : S.LTy} {L L₀ : LTyR T.parts Γ l} {r : CTm T Γ ξ l .reg} {P P₀ : CAssn T Γ} {ε ε₀ : 𝓔.E Γ}
    (h : CDerOn 𝒪 𝓔 Ax R (.reg μ₀ L₀ r P₀ ε₀)) (hμ : Mode.Below μ μ₀) (hL : SubD L L₀)
    (hP : P.Entails P₀) (hle : 𝓔.le P ε₀ ε) : CDerOn 𝒪 𝓔 Ax R (.reg μ L r P ε) :=
  .subEffectReg (hS _ rfl) _ (.conseq (hS _ rfl) _
    (.narrowReg (hS _ rfl) _ (h.toMode_reg (hS _ rfl) hμ) hL) hP) hle

theorem CDerOn.proof_block_lab {R : Bool → CRule → Prop} (hS : ∀ c, c.isGen = true → R false c)
    {μ μ₀ : Mode}
    {l k : S.LTy} {L L₀ : LTyR T.parts Γ l} {t : CTm T Γ ξ l (.lab k)} {M M₀ : LTyR T.parts Γ k}
    (h : CDerOn 𝒪 𝓔 Ax R (.lab μ₀ L₀ t M₀)) (hμ : Mode.Below μ μ₀) (hL : SubD L L₀)
    (hM : SubD M₀ M) : CDerOn 𝒪 𝓔 Ax R (.lab μ L t M) :=
  .subLab (hS _ rfl) _ (.narrowLab (hS _ rfl) _ (h.toMode_lab (hS _ rfl) hμ) hL) hM

theorem CDerOn.proof_of_bot {R : Bool → CRule → Prop} (hS : ∀ c, c.isGen = true → R false c) {μ : Mode}
    {l : S.LTy} {L : LTyR T.parts Γ l} {r : CTm T Γ ξ l .reg} {P : CAssn T Γ} {ε : 𝓔.E Γ}
    (hP : P.Entails .bot) : CDerOn 𝒪 𝓔 Ax R (.reg μ L r P ε) :=
  .conseq (hS _ rfl) _ (.subEffectReg (hS _ rfl) _ (.bot (hS _ rfl) _) (𝓔.one_le _ _)) hP

section Closure

variable {R : Bool → CRule → Prop} {X : CJudg T 𝓔 → Prop} {l k : S.LTy}

namespace GenReg

theorem proof_subEffect {μ : Mode} {L : LTyR T.parts Γ l} {r : CTm T Γ ξ l .reg} {P : CAssn T Γ}
    {ε : 𝓔.E Γ} (h : GenReg 𝒪 Ax R X μ L r P ε) :
    ∀ {P' : CAssn T Γ} {ε' : 𝓔.E Γ}, P'.Entails P → 𝓔.le P' ε ε' → GenReg 𝒪 Ax R X μ L r P' ε' := by
  induction h with
  | rule c hR hc hs hμ hL hP hle =>
    intro P' ε' hP' h'
    exact .rule c hR hc hs hμ hL (hP'.trans hP) (𝓔.le_trans (𝓔.le_conseq hle hP') h')
  | @or _ _ _ _ _ _ _ P₁ P₂ _ _ _ hP ih₁ ih₂ =>
    intro P' ε' hP' h'
    exact .or (P₁ := P'.and P₁) (P₂ := P'.and P₂)
      (ih₁ (fun _ _ hw => hw.2) (𝓔.le_conseq h' fun _ _ hw => hw.1))
      (ih₂ (fun _ _ hw => hw.2) (𝓔.le_conseq h' fun _ _ hw => hw.1))
      (fun γ _ hw => (hP γ (hP' γ hw)).imp (fun h₁ => ⟨hw, h₁⟩) fun h₂ => ⟨hw, h₂⟩)
  | @ex _ _ _ _ _ _ _ _ P₀ _ _ hP ih =>
    intro P' ε' hP' h'
    exact .ex (P₀ := P'.wk.and P₀)
      (ih (fun _ _ hw => hw.2) (𝓔.le_conseq (Vff77e904.Ref.CEffAlg.le_wk h') fun _ _ hw => hw.1))
      (fun γ _ hw => by
        obtain ⟨a, ha⟩ := hP γ (hP' γ hw)
        exact ⟨a, hw, ha⟩)
  | bot hP =>
    intro P' ε' hP' _
    exact .bot (hP'.trans hP)

theorem proof_conseq {μ : Mode} {L : LTyR T.parts Γ l} {r : CTm T Γ ξ l .reg} {P P' : CAssn T Γ}
    {ε : 𝓔.E Γ} (h : GenReg 𝒪 Ax R X μ L r P ε) (hP : P'.Entails P) : GenReg 𝒪 Ax R X μ L r P' ε :=
  h.proof_subEffect hP (𝓔.le_refl _ _)

theorem proof_narrow {μ : Mode} {L : LTyR T.parts Γ l} {r : CTm T Γ ξ l .reg} {P : CAssn T Γ}
    {ε : 𝓔.E Γ} (h : GenReg 𝒪 Ax R X μ L r P ε) :
    ∀ {L' : LTyR T.parts Γ l}, SubD L' L → GenReg 𝒪 Ax R X μ L' r P ε := by
  induction h with
  | rule c hR hc hs hμ hL hP hle => intro L' hL'; exact .rule c hR hc hs hμ (hL'.trans hL) hP hle
  | or _ _ hP ih₁ ih₂ => intro L' hL'; exact .or (ih₁ hL') (ih₂ hL') hP
  | ex _ hP ih => intro L' hL'; exact .ex (ih hL'.wk) hP
  | bot hP => intro L' _; exact .bot hP

theorem proof_toMode {μ : Mode} {L : LTyR T.parts Γ l} {r : CTm T Γ ξ l .reg} {P : CAssn T Γ}
    {ε : 𝓔.E Γ} (h : GenReg 𝒪 Ax R X μ L r P ε) :
    ∀ {μ' : Mode}, Mode.Below μ' μ → GenReg 𝒪 Ax R X μ' L r P ε := by
  induction h with
  | rule c hR hc hs hμ hL hP hle => intro μ' hμ'; exact .rule c hR hc hs (hμ'.trans hμ) hL hP hle
  | or _ _ hP ih₁ ih₂ => intro μ' hμ'; exact .or (ih₁ hμ') (ih₂ hμ') hP
  | ex _ hP ih => intro μ' hμ'; exact .ex (ih hμ') hP
  | bot hP => intro μ' _; exact .bot hP

theorem proof_mono {R' : Bool → CRule → Prop} {Y : CJudg T 𝓔 → Prop} (hR : ∀ b c, R b c → R' b c)
    (hX : ∀ j, X j → Y j) {μ : Mode} {L : LTyR T.parts Γ l} {r : CTm T Γ ξ l .reg} {P : CAssn T Γ}
    {ε : 𝓔.E Γ} (h : GenReg 𝒪 Ax R X μ L r P ε) : GenReg 𝒪 Ax R' Y μ L r P ε := by
  induction h with
  | rule c hc hsyn hs hμ hL hP hle => exact .rule c (hR _ c hc) hsyn (hs.mono hX) hμ hL hP hle
  | or _ _ hP ih₁ ih₂ => exact .or ih₁ ih₂ hP
  | ex _ hP ih => exact .ex ih hP
  | bot hP => exact .bot hP

theorem proof_toOn (hS : ∀ c, c.isGen = true → R false c) {μ : Mode} {L : LTyR T.parts Γ l}
    {r : CTm T Γ ξ l .reg} {P : CAssn T Γ} {ε : 𝓔.E Γ}
    (h : GenReg 𝒪 Ax R (CDerOn 𝒪 𝓔 Ax R) μ L r P ε) : CDerOn 𝒪 𝓔 Ax R (.reg μ L r P ε) := by
  induction h with
  | rule c hc _ hs hμ hL hP hle => exact (hs.toOn hc).proof_block_reg hS hμ hL hP hle
  | or _ _ hP ih₁ ih₂ => exact .conseq (hS _ rfl) _ (.or (hS _ rfl) _ ih₁ ih₂) hP
  | ex _ hP ih => exact .conseq (hS _ rfl) _ (.exReg (hS _ rfl) _ ih) hP
  | bot hP => exact .proof_of_bot hS hP

end GenReg

namespace GenLab

theorem proof_sub {μ : Mode} {L : LTyR T.parts Γ l} {t : CTm T Γ ξ l (.lab k)} {M M' : LTyR T.parts Γ k}
    (h : GenLab 𝒪 Ax R X μ L t M) (hM : SubD M M') : GenLab 𝒪 Ax R X μ L t M' := by
  cases h with
  | rule c hR hc hs hμ hL hM₀ => exact .rule c hR hc hs hμ hL (hM₀.trans hM)
  | meet h₁ h₂ hM₀ => exact .meet h₁ h₂ (hM₀.trans hM)
  | ex h hM₀ => exact .ex h (hM₀.trans hM)

theorem proof_narrow {μ : Mode} {L : LTyR T.parts Γ l} {t : CTm T Γ ξ l (.lab k)} {M : LTyR T.parts Γ k}
    (h : GenLab 𝒪 Ax R X μ L t M) :
    ∀ {L' : LTyR T.parts Γ l}, SubD L' L → GenLab 𝒪 Ax R X μ L' t M := by
  induction h with
  | rule c hR hc hs hμ hL hM => intro L' hL'; exact .rule c hR hc hs hμ (hL'.trans hL) hM
  | meet _ _ hM ih₁ ih₂ => intro L' hL'; exact .meet (ih₁ hL') (ih₂ hL') hM
  | ex _ hM ih => intro L' hL'; exact .ex (ih hL'.wk) hM

theorem proof_toMode {μ : Mode} {L : LTyR T.parts Γ l} {t : CTm T Γ ξ l (.lab k)} {M : LTyR T.parts Γ k}
    (h : GenLab 𝒪 Ax R X μ L t M) :
    ∀ {μ' : Mode}, Mode.Below μ' μ → GenLab 𝒪 Ax R X μ' L t M := by
  induction h with
  | rule c hR hc hs hμ hL hM => intro μ' hμ'; exact .rule c hR hc hs (hμ'.trans hμ) hL hM
  | meet _ _ hM ih₁ ih₂ => intro μ' hμ'; exact .meet (ih₁ hμ') (ih₂ hμ') hM
  | ex _ hM ih => intro μ' hμ'; exact .ex (ih hμ') hM

theorem proof_mono {R' : Bool → CRule → Prop} {Y : CJudg T 𝓔 → Prop} (hR : ∀ b c, R b c → R' b c)
    (hX : ∀ j, X j → Y j) {μ : Mode} {L : LTyR T.parts Γ l} {t : CTm T Γ ξ l (.lab k)}
    {M : LTyR T.parts Γ k} (h : GenLab 𝒪 Ax R X μ L t M) : GenLab 𝒪 Ax R' Y μ L t M := by
  induction h with
  | rule c hc hsyn hs hμ hL hM => exact .rule c (hR _ c hc) hsyn (hs.mono hX) hμ hL hM
  | meet _ _ hM ih₁ ih₂ => exact .meet ih₁ ih₂ hM
  | ex _ hM ih => exact .ex ih hM

theorem proof_toOn (hS : ∀ c, c.isGen = true → R false c) {μ : Mode} {L : LTyR T.parts Γ l}
    {t : CTm T Γ ξ l (.lab k)} {M : LTyR T.parts Γ k}
    (h : GenLab 𝒪 Ax R (CDerOn 𝒪 𝓔 Ax R) μ L t M) : CDerOn 𝒪 𝓔 Ax R (.lab μ L t M) := by
  induction h with
  | rule c hc _ hs hμ hL hM => exact (hs.toOn hc).proof_block_lab hS hμ hL hM
  | meet _ _ hM ih₁ ih₂ => exact .subLab (hS _ rfl) _ (.meet (hS _ rfl) _ ih₁ ih₂) hM
  | ex _ hM ih => exact .subLab (hS _ rfl) _ (.exLab (hS _ rfl) _ ih) hM

end GenLab

theorem CJudg.Gen.proof_mono {R' : Bool → CRule → Prop} {Y : CJudg T 𝓔 → Prop}
    (hR : ∀ b c, R b c → R' b c)
    (hX : ∀ j, X j → Y j) {j : CJudg T 𝓔} (h : CJudg.Gen 𝒪 Ax R X j) : CJudg.Gen 𝒪 Ax R' Y j := by
  cases j with
  | reg μ L r P ε => exact GenReg.proof_mono hR hX h
  | lab μ L t M => exact GenLab.proof_mono hR hX h
  | eqReg b L r r' P => exact h.imp fun c hc => ⟨hR _ c hc.1, hc.2.mono hX⟩
  | eqLab b L t t' M => exact h.imp fun c hc => ⟨hR _ c hc.1, hc.2.mono hX⟩

theorem CJudg.Gen.proof_toOn (hS : ∀ c, c.isGen = true → R false c) {j : CJudg T 𝓔}
    (h : CJudg.Gen 𝒪 Ax R (CDerOn 𝒪 𝓔 Ax R) j) : CDerOn 𝒪 𝓔 Ax R j := by
  cases j with
  | reg μ L r P ε => exact GenReg.proof_toOn hS h
  | lab μ L t M => exact GenLab.proof_toOn hS h
  | eqReg b L r r' P => exact let ⟨_, hc, hs⟩ := h; hs.toOn hc
  | eqLab b L t t' M => exact let ⟨_, hc, hs⟩ := h; hs.toOn hc

end Closure

variable {R : Bool → CRule → Prop}

theorem CDerOn.proof_gen_of_noFrame
    (hR : ∀ c, R false c → c ≠ .frameReg ∧ c ≠ .frameLab ∧ c ≠ .thenReg ∧ c ≠ .thenLab ∧
      c ≠ .roInv ∧ c ≠ .roInvTot)
    (hE : ∀ b, ¬ R b .eqEffectReg) (hE' : ∀ b, ¬ R b .eqEffectLab)
    {j : CJudg T 𝓔} (h : CDerOn 𝒪 𝓔 Ax R j) : CJudg.Gen 𝒪 Ax R (CDerOn 𝒪 𝓔 Ax R) j := by
  refine h.induction_step fun c b j hc hs => ?_
  have hb : b = j.flag := hs.flag_eq (fun e => hE b (e ▸ hc)) (fun e => hE' b (e ▸ hc))
  cases hsyn : c.isStr with
  | false =>
    subst hb
    cases j with
    | reg μ L r P ε =>
      exact GenReg.rule c hc hsyn (hs.mono fun _ h => h.1) (Mode.Below.refl _) (SubD.refl _)
        (Assn.Entails.refl _) (𝓔.le_refl _ _)
    | lab μ L t M =>
      exact GenLab.rule c hc hsyn (hs.mono fun _ h => h.1) (Mode.Below.refl _) (SubD.refl _)
        (SubD.refl _)
    | eqReg b₀ L r r' P => exact ⟨c, hc, hs.mono fun _ h => h.1⟩
    | eqLab b₀ L t t' M => exact ⟨c, hc, hs.mono fun _ h => h.1⟩
  | true =>
    cases hs with
    | forgetLab h => exact GenLab.proof_toMode h.2 (Mode.Below.part _)
    | subLab μ h hM => exact GenLab.proof_sub h.2 hM
    | narrowLab μ h hL => exact GenLab.proof_narrow h.2 hL
    | meet μ h h' => exact GenLab.meet h.2 h'.2 (SubD.refl _)
    | exLab μ h => exact GenLab.ex h.2 (SubD.refl _)
    | conseq μ h hP => exact GenReg.proof_conseq h.2 hP
    | narrowReg μ h hL => exact GenReg.proof_narrow h.2 hL
    | or μ h h' => exact GenReg.or h.2 h'.2 (Assn.Entails.refl _)
    | bot μ => exact GenReg.bot (Assn.Entails.refl _)
    | exReg μ h => exact GenReg.ex h.2 (Assn.Entails.refl _)
    | forgetReg h => exact GenReg.proof_toMode h.2 (Mode.Below.part _)
    | subEffectReg μ h hle => exact GenReg.proof_subEffect h.2 (Assn.Entails.refl _) hle
    | frameReg => exact absurd rfl (hR _ hc).1
    | frameLab => exact absurd rfl (hR _ hc).2.1
    | thenReg => exact absurd rfl (hR _ hc).2.2.1
    | thenLab => exact absurd rfl (hR _ hc).2.2.2.1
    | roInv => exact absurd rfl (hR _ hc).2.2.2.2.1
    | roInvTot => exact absurd rfl (hR _ hc).2.2.2.2.2
    | eqEffectReg => exact absurd hc (hE _)
    | eqEffectLab => exact absurd hc (hE' _)
    | _ => exact absurd hsyn (by decide)

theorem CDerOn.proof_gen (hS : ∀ c, c.isGen = true → R false c) (hI : CRule.NoRo R)
    (hE : ∀ b, ¬ R b .eqEffectReg)
    (hE' : ∀ b, ¬ R b .eqEffectLab) {j : CJudg T 𝓔} (h : CDerOn 𝒪 𝓔 Ax R j) (hj : j.IsTy) :
    CJudg.Gen 𝒪 Ax R (CDerOn 𝒪 𝓔 Ax R) j := by
  have hsub : ∀ b c, CRule.NoThen (CRule.NoFrame R) b c → R b c := fun b c hc => by
    rcases hc with hc | ⟨rfl, rfl⟩ | ⟨he, _⟩
    · exact hc.1.1
    · exact hS _ rfl
    · exact (he.elim (fun h => hE _ h.1) (fun h => hE' _ h.1)).elim
  have h' := CDerOn.proof_gen_of_noFrame (R := CRule.NoThen (CRule.NoFrame R)) (fun c hc => by
    rcases hc with hc | ⟨_, rfl⟩ | ⟨he, _⟩
    · exact ⟨hc.1.2.1, hc.1.2.2.1, hc.2.1, hc.2.2, fun e => hI.1 (e ▸ hc.1.1),
        fun e => hI.2 (e ▸ hc.1.1)⟩
    · exact ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩
    · exact (he.elim (fun h => hE _ h.1) (fun h => hE' _ h.1)).elim)
    (fun b hc => by
      rcases hc with hc | ⟨_, he⟩ | ⟨he, _⟩
      · exact hE b hc.1.1
      · exact absurd he (by decide)
      · exact (he.elim (fun h => hE _ h.1) (fun h => hE' _ h.1)).elim)
    (fun b hc => by
      rcases hc with hc | ⟨_, he⟩ | ⟨he, _⟩
      · exact hE' b hc.1.1
      · exact absurd he (by decide)
      · exact (he.elim (fun h => hE _ h.1) (fun h => hE' _ h.1)).elim)
    (h.noFrame_typing hE hE' hj).noThen
  exact h'.proof_mono hsub fun _ hj => hj.mono hsub

end Ref

end SSA.V029ee33c
