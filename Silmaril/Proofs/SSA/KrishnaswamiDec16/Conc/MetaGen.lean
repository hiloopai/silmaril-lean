module

public import Silmaril.SSA.KrishnaswamiDec16.Conc.MetaGen.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/MetaGen.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {Γ : Ctx S}

theorem SubDD16.proof_trans : {l : S.LTy} → {L M N : LTyRD16 I Γ l} → SubDD16 L M → SubDD16 M N → SubDD16 L N
  | _, _, _, _, .arr h hφ, .arr h' hφ' => .arr (h'.trans h) (hφ.trans hφ')
  | _, _, _, _, .arr _ _, .bot h' => .bot h'
  | _, _, _, _, .bot h, .arr h' _ => .bot (h'.trans h)
  | _, _, _, _, .bot _, .bot h' => .bot h'
  | _, _, _, _, .prod h₁ h₂, .prod h₁' h₂' => .prod (h₁.proof_trans h₁') (h₂.proof_trans h₂')
  | _, _, _, _, .top, .top => .top

theorem SubDD16.proof_wk {A : S.Ty} {l : S.LTy} {L M : LTyRD16 I Γ l} (h : SubDD16 L M) :
    SubDD16 (L.wk (A := A)) M.wk := by
  rw [LTyRD16.wk_eq_ren, LTyRD16.wk_eq_ren, ← LTyRD16.substS_ofRen, ← LTyRD16.substS_ofRen]
  exact h.substS _

variable {T : ThrModelD16 I} {𝓔 : CEffAlgD16 T} {Sg : SpecsD16 I} {Ax : CAxD16 T}

theorem CEffAlgD16.proof_le_wk {A : S.Ty} {P : CAssnD16 T Γ} {ε ε' : 𝓔.E Γ} (h : 𝓔.le P ε ε') :
    𝓔.le (P.wk (A := A)) (𝓔.wk ε) (𝓔.wk ε') := by
  rw [AssnD16.wk_eq_ren, ← AssnD16.substS_ofRen, 𝓔.wk_eq, 𝓔.wk_eq]
  exact 𝓔.le_subst _ h

theorem CDerOnD16.proof_block_reg {R : Bool → CRuleD16 → Prop} (hS : ∀ c, c.isGen = true → R false c)
    {μ μ₀ : Mode}
    {l : S.LTy} {L L₀ : LTyRD16 T.parts Γ l} {r : CTmD16 T Γ l .reg} {P P₀ : CAssnD16 T Γ} {ε ε₀ : 𝓔.E Γ}
    (h : CDerOnD16 Sg 𝓔 Ax R (.reg μ₀ L₀ r P₀ ε₀)) (hμ : Mode.Below μ μ₀) (hL : SubDD16 L L₀)
    (hP : P.Entails P₀) (hle : 𝓔.le P ε₀ ε) : CDerOnD16 Sg 𝓔 Ax R (.reg μ L r P ε) :=
  .subEffectReg (hS _ rfl) _ (.conseq (hS _ rfl) _
    (.narrowReg (hS _ rfl) _ (h.toMode_reg (hS _ rfl) hμ) hL) hP) hle

theorem CDerOnD16.proof_block_lab {R : Bool → CRuleD16 → Prop} (hS : ∀ c, c.isGen = true → R false c)
    {μ μ₀ : Mode}
    {l k : S.LTy} {L L₀ : LTyRD16 T.parts Γ l} {t : CTmD16 T Γ l (.lab k)} {M M₀ : LTyRD16 T.parts Γ k}
    (h : CDerOnD16 Sg 𝓔 Ax R (.lab μ₀ L₀ t M₀)) (hμ : Mode.Below μ μ₀) (hL : SubDD16 L L₀)
    (hM : SubDD16 M₀ M) : CDerOnD16 Sg 𝓔 Ax R (.lab μ L t M) :=
  .subLab (hS _ rfl) _ (.narrowLab (hS _ rfl) _ (h.toMode_lab (hS _ rfl) hμ) hL) hM

theorem CDerOnD16.proof_of_bot {R : Bool → CRuleD16 → Prop} (hS : ∀ c, c.isGen = true → R false c) {μ : Mode}
    {l : S.LTy} {L : LTyRD16 T.parts Γ l} {r : CTmD16 T Γ l .reg} {P : CAssnD16 T Γ} {ε : 𝓔.E Γ}
    (hP : P.Entails .bot) : CDerOnD16 Sg 𝓔 Ax R (.reg μ L r P ε) :=
  .conseq (hS _ rfl) _ (.subEffectReg (hS _ rfl) _ (.bot (hS _ rfl) _) (𝓔.one_le _ _)) hP

section Closure

variable {R : Bool → CRuleD16 → Prop} {X : CJudgD16 T 𝓔 → Prop} {l k : S.LTy}

namespace GenRegD16

theorem proof_subEffect {μ : Mode} {L : LTyRD16 T.parts Γ l} {r : CTmD16 T Γ l .reg} {P : CAssnD16 T Γ}
    {ε : 𝓔.E Γ} (h : GenRegD16 Sg Ax R X μ L r P ε) :
    ∀ {P' : CAssnD16 T Γ} {ε' : 𝓔.E Γ}, P'.Entails P → 𝓔.le P' ε ε' → GenRegD16 Sg Ax R X μ L r P' ε' := by
  induction h with
  | rule c hR hc hs hμ hL hP hle =>
    intro P' ε' hP' h'
    exact .rule c hR hc hs hμ hL (hP'.trans hP) (𝓔.le_trans (𝓔.le_conseq hle hP') h')
  | @or _ _ _ _ _ _ P₁ P₂ _ _ _ hP ih₁ ih₂ =>
    intro P' ε' hP' h'
    exact .or (P₁ := P'.and P₁) (P₂ := P'.and P₂)
      (ih₁ (fun _ _ hw => hw.2) (𝓔.le_conseq h' fun _ _ hw => hw.1))
      (ih₂ (fun _ _ hw => hw.2) (𝓔.le_conseq h' fun _ _ hw => hw.1))
      (fun γ _ hw => (hP γ (hP' γ hw)).imp (fun h₁ => ⟨hw, h₁⟩) fun h₂ => ⟨hw, h₂⟩)
  | @ex _ _ _ _ _ _ _ P₀ _ _ hP ih =>
    intro P' ε' hP' h'
    exact .ex (P₀ := P'.wk.and P₀)
      (ih (fun _ _ hw => hw.2) (𝓔.le_conseq (CEffAlgD16.proof_le_wk h') fun _ _ hw => hw.1))
      (fun γ _ hw => by
        obtain ⟨a, ha⟩ := hP γ (hP' γ hw)
        exact ⟨a, hw, ha⟩)
  | bot hP =>
    intro P' ε' hP' _
    exact .bot (hP'.trans hP)

theorem proof_conseq {μ : Mode} {L : LTyRD16 T.parts Γ l} {r : CTmD16 T Γ l .reg} {P P' : CAssnD16 T Γ}
    {ε : 𝓔.E Γ} (h : GenRegD16 Sg Ax R X μ L r P ε) (hP : P'.Entails P) : GenRegD16 Sg Ax R X μ L r P' ε :=
  h.proof_subEffect hP (𝓔.le_refl _ _)

theorem proof_narrow {μ : Mode} {L : LTyRD16 T.parts Γ l} {r : CTmD16 T Γ l .reg} {P : CAssnD16 T Γ}
    {ε : 𝓔.E Γ} (h : GenRegD16 Sg Ax R X μ L r P ε) :
    ∀ {L' : LTyRD16 T.parts Γ l}, SubDD16 L' L → GenRegD16 Sg Ax R X μ L' r P ε := by
  induction h with
  | rule c hR hc hs hμ hL hP hle => intro L' hL'; exact .rule c hR hc hs hμ (hL'.proof_trans hL) hP hle
  | or _ _ hP ih₁ ih₂ => intro L' hL'; exact .or (ih₁ hL') (ih₂ hL') hP
  | ex _ hP ih => intro L' hL'; exact .ex (ih hL'.proof_wk) hP
  | bot hP => intro L' _; exact .bot hP

theorem proof_toMode {μ : Mode} {L : LTyRD16 T.parts Γ l} {r : CTmD16 T Γ l .reg} {P : CAssnD16 T Γ}
    {ε : 𝓔.E Γ} (h : GenRegD16 Sg Ax R X μ L r P ε) :
    ∀ {μ' : Mode}, Mode.Below μ' μ → GenRegD16 Sg Ax R X μ' L r P ε := by
  induction h with
  | rule c hR hc hs hμ hL hP hle => intro μ' hμ'; exact .rule c hR hc hs (hμ'.trans hμ) hL hP hle
  | or _ _ hP ih₁ ih₂ => intro μ' hμ'; exact .or (ih₁ hμ') (ih₂ hμ') hP
  | ex _ hP ih => intro μ' hμ'; exact .ex (ih hμ') hP
  | bot hP => intro μ' _; exact .bot hP

theorem proof_mono {R' : Bool → CRuleD16 → Prop} {Y : CJudgD16 T 𝓔 → Prop} (hR : ∀ b c, R b c → R' b c)
    (hX : ∀ j, X j → Y j) {μ : Mode} {L : LTyRD16 T.parts Γ l} {r : CTmD16 T Γ l .reg} {P : CAssnD16 T Γ}
    {ε : 𝓔.E Γ} (h : GenRegD16 Sg Ax R X μ L r P ε) : GenRegD16 Sg Ax R' Y μ L r P ε := by
  induction h with
  | rule c hc hsyn hs hμ hL hP hle => exact .rule c (hR _ c hc) hsyn (hs.mono hX) hμ hL hP hle
  | or _ _ hP ih₁ ih₂ => exact .or ih₁ ih₂ hP
  | ex _ hP ih => exact .ex ih hP
  | bot hP => exact .bot hP

theorem proof_toOn (hS : ∀ c, c.isGen = true → R false c) {μ : Mode} {L : LTyRD16 T.parts Γ l}
    {r : CTmD16 T Γ l .reg} {P : CAssnD16 T Γ} {ε : 𝓔.E Γ}
    (h : GenRegD16 Sg Ax R (CDerOnD16 Sg 𝓔 Ax R) μ L r P ε) : CDerOnD16 Sg 𝓔 Ax R (.reg μ L r P ε) := by
  induction h with
  | rule c hc _ hs hμ hL hP hle => exact (hs.toOn hc).proof_block_reg hS hμ hL hP hle
  | or _ _ hP ih₁ ih₂ => exact .conseq (hS _ rfl) _ (.or (hS _ rfl) _ ih₁ ih₂) hP
  | ex _ hP ih => exact .conseq (hS _ rfl) _ (.exReg (hS _ rfl) _ ih) hP
  | bot hP => exact .proof_of_bot hS hP

end GenRegD16

namespace GenLabD16

theorem proof_sub {μ : Mode} {L : LTyRD16 T.parts Γ l} {t : CTmD16 T Γ l (.lab k)} {M M' : LTyRD16 T.parts Γ k}
    (h : GenLabD16 Sg Ax R X μ L t M) (hM : SubDD16 M M') : GenLabD16 Sg Ax R X μ L t M' := by
  cases h with
  | rule c hR hc hs hμ hL hM₀ => exact .rule c hR hc hs hμ hL (hM₀.proof_trans hM)
  | meet h₁ h₂ hM₀ => exact .meet h₁ h₂ (hM₀.proof_trans hM)
  | ex h hM₀ => exact .ex h (hM₀.proof_trans hM)

theorem proof_narrow {μ : Mode} {L : LTyRD16 T.parts Γ l} {t : CTmD16 T Γ l (.lab k)} {M : LTyRD16 T.parts Γ k}
    (h : GenLabD16 Sg Ax R X μ L t M) :
    ∀ {L' : LTyRD16 T.parts Γ l}, SubDD16 L' L → GenLabD16 Sg Ax R X μ L' t M := by
  induction h with
  | rule c hR hc hs hμ hL hM => intro L' hL'; exact .rule c hR hc hs hμ (hL'.proof_trans hL) hM
  | meet _ _ hM ih₁ ih₂ => intro L' hL'; exact .meet (ih₁ hL') (ih₂ hL') hM
  | ex _ hM ih => intro L' hL'; exact .ex (ih hL'.proof_wk) hM

theorem proof_toMode {μ : Mode} {L : LTyRD16 T.parts Γ l} {t : CTmD16 T Γ l (.lab k)} {M : LTyRD16 T.parts Γ k}
    (h : GenLabD16 Sg Ax R X μ L t M) :
    ∀ {μ' : Mode}, Mode.Below μ' μ → GenLabD16 Sg Ax R X μ' L t M := by
  induction h with
  | rule c hR hc hs hμ hL hM => intro μ' hμ'; exact .rule c hR hc hs (hμ'.trans hμ) hL hM
  | meet _ _ hM ih₁ ih₂ => intro μ' hμ'; exact .meet (ih₁ hμ') (ih₂ hμ') hM
  | ex _ hM ih => intro μ' hμ'; exact .ex (ih hμ') hM

theorem proof_mono {R' : Bool → CRuleD16 → Prop} {Y : CJudgD16 T 𝓔 → Prop} (hR : ∀ b c, R b c → R' b c)
    (hX : ∀ j, X j → Y j) {μ : Mode} {L : LTyRD16 T.parts Γ l} {t : CTmD16 T Γ l (.lab k)}
    {M : LTyRD16 T.parts Γ k} (h : GenLabD16 Sg Ax R X μ L t M) : GenLabD16 Sg Ax R' Y μ L t M := by
  induction h with
  | rule c hc hsyn hs hμ hL hM => exact .rule c (hR _ c hc) hsyn (hs.mono hX) hμ hL hM
  | meet _ _ hM ih₁ ih₂ => exact .meet ih₁ ih₂ hM
  | ex _ hM ih => exact .ex ih hM

theorem proof_toOn (hS : ∀ c, c.isGen = true → R false c) {μ : Mode} {L : LTyRD16 T.parts Γ l}
    {t : CTmD16 T Γ l (.lab k)} {M : LTyRD16 T.parts Γ k}
    (h : GenLabD16 Sg Ax R (CDerOnD16 Sg 𝓔 Ax R) μ L t M) : CDerOnD16 Sg 𝓔 Ax R (.lab μ L t M) := by
  induction h with
  | rule c hc _ hs hμ hL hM => exact (hs.toOn hc).proof_block_lab hS hμ hL hM
  | meet _ _ hM ih₁ ih₂ => exact .subLab (hS _ rfl) _ (.meet (hS _ rfl) _ ih₁ ih₂) hM
  | ex _ hM ih => exact .subLab (hS _ rfl) _ (.exLab (hS _ rfl) _ ih) hM

end GenLabD16

theorem CJudgD16.Gen.proof_mono {R' : Bool → CRuleD16 → Prop} {Y : CJudgD16 T 𝓔 → Prop}
    (hR : ∀ b c, R b c → R' b c)
    (hX : ∀ j, X j → Y j) {j : CJudgD16 T 𝓔} (h : j.Gen Sg Ax R X) : j.Gen Sg Ax R' Y := by
  cases j with
  | reg μ L r P ε => exact GenRegD16.proof_mono hR hX h
  | lab μ L t M => exact GenLabD16.proof_mono hR hX h
  | eqReg b L r r' P => exact h.imp fun c hc => ⟨hR _ c hc.1, hc.2.mono hX⟩
  | eqLab b L t t' M => exact h.imp fun c hc => ⟨hR _ c hc.1, hc.2.mono hX⟩

theorem CJudgD16.Gen.proof_toOn (hS : ∀ c, c.isGen = true → R false c) {j : CJudgD16 T 𝓔}
    (h : j.Gen Sg Ax R (CDerOnD16 Sg 𝓔 Ax R)) : CDerOnD16 Sg 𝓔 Ax R j := by
  cases j with
  | reg μ L r P ε => exact GenRegD16.proof_toOn hS h
  | lab μ L t M => exact GenLabD16.proof_toOn hS h
  | eqReg b L r r' P => exact let ⟨_, hc, hs⟩ := h; hs.toOn hc
  | eqLab b L t t' M => exact let ⟨_, hc, hs⟩ := h; hs.toOn hc

end Closure

variable {R : Bool → CRuleD16 → Prop}

theorem CDerOnD16.proof_gen_of_noFrame
    (hR : ∀ c, R false c → c ≠ .frameReg ∧ c ≠ .frameLab ∧ c ≠ .thenReg ∧ c ≠ .thenLab ∧
      c ≠ .roInv ∧ c ≠ .eqEffectReg ∧ c ≠ .eqEffectLab)
    {j : CJudgD16 T 𝓔} (h : CDerOnD16 Sg 𝓔 Ax R j) : j.Gen Sg Ax R (CDerOnD16 Sg 𝓔 Ax R) := by
  refine h.induction_step fun c j hc hs => ?_
  cases hsyn : c.isStr with
  | false =>
    cases j with
    | reg μ L r P ε =>
      exact GenRegD16.rule c hc hsyn (hs.mono fun _ h => h.1) (Mode.Below.refl _) (SubDD16.refl _)
        (AssnD16.Entails.refl _) (𝓔.le_refl _ _)
    | lab μ L t M =>
      exact GenLabD16.rule c hc hsyn (hs.mono fun _ h => h.1) (Mode.Below.refl _) (SubDD16.refl _)
        (SubDD16.refl _)
    | eqReg b L r r' P => exact ⟨c, hc, hs.mono fun _ h => h.1⟩
    | eqLab b L t t' M => exact ⟨c, hc, hs.mono fun _ h => h.1⟩
  | true =>
    cases hs with
    | forgetLab h => exact GenLabD16.proof_toMode h.2 (Mode.Below.part _)
    | subLab μ h hM => exact GenLabD16.proof_sub h.2 hM
    | narrowLab μ h hL => exact GenLabD16.proof_narrow h.2 hL
    | meet μ h h' => exact GenLabD16.meet h.2 h'.2 (SubDD16.refl _)
    | exLab μ h => exact GenLabD16.ex h.2 (SubDD16.refl _)
    | conseq μ h hP => exact GenRegD16.proof_conseq h.2 hP
    | narrowReg μ h hL => exact GenRegD16.proof_narrow h.2 hL
    | or μ h h' => exact GenRegD16.or h.2 h'.2 (AssnD16.Entails.refl _)
    | bot μ => exact GenRegD16.bot (AssnD16.Entails.refl _)
    | exReg μ h => exact GenRegD16.ex h.2 (AssnD16.Entails.refl _)
    | forgetReg h => exact GenRegD16.proof_toMode h.2 (Mode.Below.part _)
    | subEffectReg μ h hle => exact GenRegD16.proof_subEffect h.2 (AssnD16.Entails.refl _) hle
    | frameReg => exact absurd rfl (hR _ hc).1
    | frameLab => exact absurd rfl (hR _ hc).2.1
    | thenReg => exact absurd rfl (hR _ hc).2.2.1
    | thenLab => exact absurd rfl (hR _ hc).2.2.2.1
    | roInv => exact absurd rfl (hR _ hc).2.2.2.2.1
    | eqEffectReg => exact absurd rfl (hR _ hc).2.2.2.2.2.1
    | eqEffectLab => exact absurd rfl (hR _ hc).2.2.2.2.2.2
    | _ => exact absurd hsyn (by decide)

theorem CDerOnD16.proof_gen (hS : ∀ c, c.isGen = true → R false c) (hI : ¬ R false .roInv)
    (hE : ¬ R false .eqEffectReg)
    (hE' : ¬ R false .eqEffectLab) {j : CJudgD16 T 𝓔} (h : CDerOnD16 Sg 𝓔 Ax R j) (hj : j.IsTy) :
    j.Gen Sg Ax R (CDerOnD16 Sg 𝓔 Ax R) := by
  have hsub : ∀ b c, CRuleD16.NoThen (CRuleD16.NoFrame R) b c → R b c := fun b c hc => by
    rcases hc with hc | ⟨rfl, rfl⟩ | ⟨he, _⟩
    · exact hc.1.1
    · exact hS _ rfl
    · exact (he.elim (fun h => hE h.1) (fun h => hE' h.1)).elim
  have h' := CDerOnD16.proof_gen_of_noFrame (R := CRuleD16.NoThen (CRuleD16.NoFrame R)) (fun c hc => by
    rcases hc with hc | ⟨_, rfl⟩ | ⟨he, _⟩
    · exact ⟨hc.1.2.1, hc.1.2.2.1, hc.2.1, hc.2.2, fun e => hI (e ▸ hc.1.1),
        fun e => hE (e ▸ hc.1.1), fun e => hE' (e ▸ hc.1.1)⟩
    · exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
    · exact (he.elim (fun h => hE h.1) (fun h => hE' h.1)).elim)
    (h.noFrame_typing hE hE' hj).noThen
  exact h'.proof_mono hsub fun _ hj => hj.mono hsub

end Ref

end SSA
