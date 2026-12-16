module

public import Silmaril.SSA.KrishnaswamiDec16.Conc.MetaThen.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/MetaThen.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {Γ : Ctx S}

namespace LTyRD16

theorem proof_seq_wk {A : S.Ty} (φ : Fx) : {l : S.LTy} → (L : LTyRD16 I Γ l) →
    (L.seq φ).wk (A := A) = L.wk.seq φ
  | _, .arr _ _ _ => rfl
  | _, .prod L M =>
      show LTyRD16.prod ((L.seq φ).wk (A := A)) (M.seq φ).wk = LTyRD16.prod (L.wk.seq φ) (M.wk.seq φ) from
        congr (congrArg LTyRD16.prod (proof_seq_wk φ L)) (proof_seq_wk φ M)
  | _, .top => rfl

theorem proof_lower_seq {O : S.Ty} (ρ : I.ty O → I.ty O → Prop)
    (hρ : ∀ (π : FinPerm 𝔸) m n, ρ m n → ρ (π • m) (π • n)) (φ : Fx) : {k : S.LTy} →
    (M : LTyRD16 I (O :: Γ) k) → (M.lower ρ hρ).seq φ = (M.seq φ).lower ρ hρ
  | _, .arr _ _ _ => rfl
  | _, .prod L M =>
      show LTyRD16.prod ((L.lower ρ hρ).seq φ) ((M.lower ρ hρ).seq φ) =
          LTyRD16.prod ((L.seq φ).lower ρ hρ) ((M.seq φ).lower ρ hρ) from
        congr (congrArg LTyRD16.prod (proof_lower_seq ρ hρ φ L)) (proof_lower_seq ρ hρ φ M)
  | _, .top => rfl

theorem proof_ex_seq {A : S.Ty} (φ : Fx) : {l : S.LTy} → (L : LTyRD16 I (A :: Γ) l) →
    L.ex.seq φ = (L.seq φ).ex
  | _, .arr _ _ _ => rfl
  | _, .prod L M =>
      show LTyRD16.prod (L.ex.seq φ) (M.ex.seq φ) = LTyRD16.prod (L.seq φ).ex (M.seq φ).ex from
        congr (congrArg LTyRD16.prod (proof_ex_seq φ L)) (proof_ex_seq φ M)
  | _, .top => rfl

theorem proof_seq_seq (a b : Fx) : {l : S.LTy} → (L : LTyRD16 I Γ l) → (L.seq a).seq b = L.seq (a.both b)
  | _, .arr A P φ => congrArg (LTyRD16.arr A P) (Fx.both_assoc φ a b)
  | _, .prod L M =>
      show LTyRD16.prod ((L.seq a).seq b) ((M.seq a).seq b) =
          LTyRD16.prod (L.seq (a.both b)) (M.seq (a.both b)) from
        congr (congrArg LTyRD16.prod (proof_seq_seq a b L)) (proof_seq_seq a b M)
  | _, .top => rfl

theorem proof_meet_seq (φ : Fx) : {l : S.LTy} → (L M : LTyRD16 I Γ l) →
    (L.meet M).seq φ = (L.seq φ).meet (M.seq φ)
  | _, .arr A P _, .arr _ P' _ => congrArg (LTyRD16.arr A (P.or P')) (Fx.both_both_right _ _ φ)
  | _, .prod L M, .prod L' M' =>
      show LTyRD16.prod ((L.meet L').seq φ) ((M.meet M').seq φ) =
          LTyRD16.prod ((L.seq φ).meet (L'.seq φ)) ((M.seq φ).meet (M'.seq φ)) from
        congr (congrArg LTyRD16.prod (proof_meet_seq φ L L')) (proof_meet_seq φ M M')
  | _, .top, .top => rfl

end LTyRD16

namespace SubDD16

theorem proof_seq_mono (φ : Fx) : {l : S.LTy} → {L M : LTyRD16 I Γ l} → SubDD16 L M →
    SubDD16 (L.seq φ) (M.seq φ)
  | _, _, _, .arr h hφ => .arr h (Fx.both_le_both hφ φ)
  | _, _, _, .bot h => .bot h
  | _, _, _, .prod h h' => .prod (proof_seq_mono φ h) (proof_seq_mono φ h')
  | _, _, _, .top => .top

end SubDD16

variable {T : ThrModelD16 I} {𝓔 : CEffAlgD16 T} {Sg : SpecsD16 I} {Ax : CAxD16 T}

theorem CJudgD16.ThenOK.proof_der {R : Bool → CRuleD16 → Prop} {j : CJudgD16 T 𝓔} (h : j.ThenOK Sg Ax R) :
    CDerOnD16 Sg 𝓔 Ax R j := by
  cases j with
  | reg μ L r P ε => exact h.1
  | lab μ L t M => exact h.1
  | eqReg b L r r' P => exact h
  | eqLab b L t t' M => exact h

/-- A rule of `R` that is not `then`. -/
local macro "ok " h:ident : term =>
  `((Or.inl ⟨$h, by decide, by decide⟩ : CRuleD16.NoThen _ _ _))

/-- `sub-effect` -/
local macro "se" : term => `((Or.inr (Or.inl ⟨rfl, rfl⟩) : CRuleD16.NoThen _ false CRuleD16.subEffectReg))

theorem CDerOnD16.proof_thenOK {R : Bool → CRuleD16 → Prop} {j : CJudgD16 T 𝓔}
    (h : CDerOnD16 Sg 𝓔 Ax R j) : j.ThenOK Sg Ax (CRuleD16.NoThen R) := by
  -- a premise under a binder, with `δ` weakened
  have wk1 : ∀ {Γ : Ctx S} {A : S.Ty} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {μ : Mode}
      {r : CTmD16 T (A :: Γ) l .reg} {P : CAssnD16 T (A :: Γ)} {ε : 𝓔.E Γ},
      (∀ δ' : 𝓔.E (A :: Γ), CDerOnD16 Sg 𝓔 Ax (CRuleD16.NoThen R)
        (.reg μ (L.wk.seq (𝓔.fx δ')) r P (𝓔.seq (𝓔.wk ε) δ'))) →
      ∀ δ : 𝓔.E Γ, CDerOnD16 Sg 𝓔 Ax (CRuleD16.NoThen R)
        (.reg μ (L.seq (𝓔.fx δ)).wk r P (𝓔.wk (𝓔.seq ε δ))) := fun ih δ => by
    have h := ih (𝓔.wk δ)
    rwa [𝓔.fx_wk_eq, ← LTyRD16.proof_seq_wk, 𝓔.wk_seq] at h
  induction h with
  | stoup hc μ => exact ⟨.stoup (ok hc) μ, fun _ => .stoup (ok hc) μ⟩
  | fst hc μ _ ih => exact ⟨.fst (ok hc) μ ih.1, fun δ => .fst (ok hc) μ (ih.2 δ)⟩
  | snd hc μ _ ih => exact ⟨.snd (ok hc) μ ih.1, fun δ => .snd (ok hc) μ (ih.2 δ)⟩
  | pair hc μ _ _ ih ih' =>
    exact ⟨.pair (ok hc) μ ih.1 ih'.1, fun δ => .pair (ok hc) μ (ih.2 δ) (ih'.2 δ)⟩
  | top hc μ => exact ⟨.top (ok hc) μ, fun _ => .top (ok hc) μ⟩
  | lam hc μ _ ih =>
    refine ⟨.lam (ok hc) μ ih.1, fun δ => ?_⟩
    have h := ih.2 (𝓔.wk δ)
    rw [𝓔.fx_wk_eq, ← LTyRD16.proof_seq_wk] at h
    have h' := CDerOnD16.lam (ok hc) μ h
    rw [𝓔.fx_seq_eq, 𝓔.fx_wk_eq] at h'
    exact h'
  | fix hc _ _ ih ih' =>
    exact ⟨.fix (ok hc) ih.1 ih'.1, fun δ => .fix (ok hc) (ih.2 δ) (ih'.2 δ)⟩
  | fixTotal hc ρ hρ hwf _ _ ih ih' =>
    refine ⟨.fixTotal (ok hc) ρ hρ hwf ih.1 ih'.1, fun δ => ?_⟩
    have h := ih'.2 (𝓔.wk δ)
    rw [𝓔.fx_wk_eq, LTyRD16.seq_prod, ← LTyRD16.proof_seq_wk, LTyRD16.proof_lower_seq] at h
    rw [LTyRD16.proof_ex_seq]
    exact .fixTotal (ok hc) ρ hρ hwf (ih.2 δ) h
  | forgetLab hc _ ih =>
    exact ⟨.forgetLab (ok hc) ih.1, fun δ => .forgetLab (ok hc) (ih.2 δ)⟩
  | sletLab hc μ _ _ ih ih' =>
    exact ⟨.sletLab (ok hc) μ ih.1 ih'.1, fun δ => .sletLab (ok hc) μ (ih.2 δ) (ih'.2 δ)⟩
  | subLab hc μ _ hM ih =>
    exact ⟨.subLab (ok hc) μ ih.1 hM, fun δ => .subLab (ok hc) μ (ih.2 δ) (hM.proof_seq_mono _)⟩
  | narrowLab hc μ _ hL ih =>
    exact ⟨.narrowLab (ok hc) μ ih.1 hL, fun δ => .narrowLab (ok hc) μ (ih.2 δ) (hL.proof_seq_mono _)⟩
  | meet hc μ _ _ ih ih' =>
    refine ⟨.meet (ok hc) μ ih.1 ih'.1, fun δ => ?_⟩
    rw [LTyRD16.proof_meet_seq]
    exact .meet (ok hc) μ (ih.2 δ) (ih'.2 δ)
  | frameLab hc μ _ F ih =>
    refine ⟨.frameLab (ok hc) μ ih.1 F, fun δ => ?_⟩
    rw [← LTyRD16.seq_star, ← LTyRD16.seq_star]
    exact .frameLab (ok hc) μ (ih.2 δ) F
  | exLab hc μ _ ih =>
    refine ⟨.exLab (ok hc) μ ih.1, fun δ => ?_⟩
    have h := ih.2 (𝓔.wk δ)
    rw [𝓔.fx_wk_eq, ← LTyRD16.proof_seq_wk] at h
    rw [LTyRD16.proof_ex_seq]
    exact .exLab (ok hc) μ h
  | app hc μ _ v hφ ih =>
    exact ⟨.app (ok hc) μ ih.1 v hφ, fun δ => .app (ok hc) μ (ih.2 δ) v
      ((Fx.both_le_both hφ _).trans (𝓔.fx_seq _ _))⟩
  | let_ hc μ _ ih =>
    exact ⟨.let_ (ok hc) μ ih.1, fun δ => .let_ (ok hc) μ (wk1 ih.2 δ)⟩
  | letpair hc μ _ ih =>
    refine ⟨.letpair (ok hc) μ ih.1, fun δ => ?_⟩
    have h := ih.2 (𝓔.wk (𝓔.wk δ))
    rw [𝓔.fx_wk_eq, 𝓔.fx_wk_eq, ← LTyRD16.proof_seq_wk, ← LTyRD16.proof_seq_wk, 𝓔.wk_seq, 𝓔.wk_seq] at h
    exact .letpair (ok hc) μ h
  | case hc μ _ _ ih ih' =>
    exact ⟨.case (ok hc) μ ih.1 ih'.1, fun δ => .subEffectReg se μ
      (.case (ok hc) μ (wk1 ih.2 δ) (wk1 ih'.2 δ)) (𝓔.join_seq_le _ _ _ _)⟩
  | abort hc μ v =>
    exact ⟨.abort (ok hc) μ v, fun δ => .subEffectReg se μ (.abort (ok hc) μ v) (𝓔.one_le_seq _ δ)⟩
  | sletReg hc μ _ _ ih ih' =>
    exact ⟨.sletReg (ok hc) μ ih.1 ih'.1, fun δ => .sletReg (ok hc) μ (ih.2 δ) (ih'.2 δ)⟩
  | conseq hc μ _ hP ih =>
    exact ⟨.conseq (ok hc) μ ih.1 hP, fun δ => .conseq (ok hc) μ (ih.2 δ) hP⟩
  | narrowReg hc μ _ hL ih =>
    exact ⟨.narrowReg (ok hc) μ ih.1 hL, fun δ => .narrowReg (ok hc) μ (ih.2 δ) (hL.proof_seq_mono _)⟩
  | or hc μ _ _ ih ih' =>
    exact ⟨.or (ok hc) μ ih.1 ih'.1, fun δ => .or (ok hc) μ (ih.2 δ) (ih'.2 δ)⟩
  | bot hc μ =>
    exact ⟨.bot (ok hc) μ, fun δ => .subEffectReg se μ (.bot (ok hc) μ) (𝓔.one_le_seq _ δ)⟩
  | frameReg hc μ _ F ih =>
    refine ⟨.frameReg (ok hc) μ ih.1 F, fun δ => ?_⟩
    rw [← LTyRD16.seq_star]
    exact .frameReg (ok hc) μ (ih.2 δ) F
  | exReg hc μ _ ih =>
    exact ⟨.exReg (ok hc) μ ih.1, fun δ => .exReg (ok hc) μ (wk1 ih.2 δ)⟩
  | forgetReg hc _ ih =>
    exact ⟨.forgetReg (ok hc) ih.1, fun δ => .forgetReg (ok hc) (ih.2 δ)⟩
  | op hc μ v e _ ih =>
    exact ⟨.op (ok hc) μ v e ih.1, fun δ => .subEffectReg se μ
      (.op (ok hc) μ v e (wk1 ih.2 δ)) (𝓔.seq_assoc _ _ _ _)⟩
  | opFresh hc μ v e hf _ ih =>
    exact ⟨.opFresh (ok hc) μ v e hf ih.1, fun δ => .subEffectReg se μ
      (.opFresh (ok hc) μ v e hf (wk1 ih.2 δ)) (𝓔.seq_assoc _ _ _ _)⟩
  | observe hc μ e hf _ ih =>
    exact ⟨.observe (ok hc) μ e hf ih.1, fun δ => .subEffectReg se μ
      (.observe (ok hc) μ e hf (wk1 ih.2 δ)) (𝓔.seq_assoc _ _ _ _)⟩
  | fork hc hΦ hent hP _ _ ihc ih =>
    exact ⟨.fork (ok hc) hΦ hent hP ihc.1 ih.1, fun δ => .subEffectReg se .part
      (.fork (ok hc) hΦ hent hP ihc.1 (wk1 ih.2 δ)) (𝓔.fork_seq _ _ _ _)⟩
  | forkTotal hc hΦ hent hP hH _ _ ihc ih =>
    exact ⟨.forkTotal (ok hc) hΦ hent hP hH ihc.1 ih.1, fun δ => .subEffectReg se .tot
      (.forkTotal (ok hc) hΦ hent hP hH ihc.1 (wk1 ih.2 δ)) (𝓔.fork_seq _ _ _ _)⟩
  | join hc _ ih =>
    exact ⟨.join (ok hc) ih.1, fun δ => .subEffectReg se .part
      (.join (ok hc) (ih.2 δ)) (𝓔.seq_assoc _ _ _ _)⟩
  | joinTotal hc hb _ ih =>
    exact ⟨.joinTotal (ok hc) hb ih.1, fun δ => .subEffectReg se .tot
      (.joinTotal (ok hc) hb (ih.2 δ)) (𝓔.seq_assoc _ _ _ _)⟩
  | detach hc μ he _ ih =>
    exact ⟨.detach (ok hc) μ he ih.1, fun δ => .subEffectReg se μ
      (.detach (ok hc) μ he (ih.2 δ)) (𝓔.seq_assoc _ _ _ _)⟩
  | newlock hc μ hR' hH _ ih =>
    exact ⟨.newlock (ok hc) μ hR' hH ih.1, fun δ => .subEffectReg se μ
      (.newlock (ok hc) μ hR' hH (wk1 ih.2 δ)) (𝓔.seq_assoc _ _ _ _)⟩
  | acquire hc μ hb _ ih =>
    exact ⟨.acquire (ok hc) μ hb ih.1, fun δ => .subEffectReg se μ
      (.acquire (ok hc) μ hb (ih.2 δ)) (𝓔.seq_assoc _ _ _ _)⟩
  | acquire1 hc μ hb _ ih =>
    exact ⟨.acquire1 (ok hc) μ hb ih.1, fun δ => .subEffectReg se μ
      (.acquire1 (ok hc) μ hb (ih.2 δ)) (𝓔.seq_assoc _ _ _ _)⟩
  | release hc μ hH _ ih =>
    exact ⟨.release (ok hc) μ hH ih.1, fun δ => .subEffectReg se μ
      (.release (ok hc) μ hH (ih.2 δ)) (𝓔.seq_assoc _ _ _ _)⟩
  | destroy hc μ _ ih =>
    exact ⟨.destroy (ok hc) μ ih.1, fun δ => .subEffectReg se μ
      (.destroy (ok hc) μ (ih.2 δ)) (𝓔.seq_assoc _ _ _ _)⟩
  | subEffectReg hc μ _ hle ih =>
    exact ⟨.subEffectReg (ok hc) μ ih.1 hle, fun δ =>
      .subEffectReg (ok hc) μ (ih.2 δ) (CEffAlgD16.seq_mono_left hle δ)⟩
  | thenReg _ μ _ δ₀ ih =>
    refine ⟨ih.2 δ₀, fun δ => ?_⟩
    rw [LTyRD16.proof_seq_seq, ← 𝓔.fx_seq_eq]
    exact .subEffectReg se μ (ih.2 (𝓔.seq δ₀ δ)) (𝓔.seq_assoc _ _ _ _)
  | thenLab _ μ _ δ₀ ih =>
    refine ⟨ih.2 δ₀, fun δ => ?_⟩
    rw [LTyRD16.proof_seq_seq, LTyRD16.proof_seq_seq, ← 𝓔.fx_seq_eq]
    exact ih.2 (𝓔.seq δ₀ δ)
  | roInv hc μ _ hro F' F δ₀ ih =>
    refine ⟨.roInv (ok hc) μ ih.1 hro F' F δ₀, fun δ => ?_⟩
    rw [LTyRD16.proof_seq_seq, ← 𝓔.fx_seq_eq]
    exact .subEffectReg se μ (.roInv (ok hc) μ ih.1 hro F' F (𝓔.seq δ₀ δ)) (𝓔.seq_assoc _ _ _ _)

  | eqEffectReg hc μ _ _ _ ih ihe ih' =>
    refine ⟨.eqEffectReg (ok hc) μ ih.1 ihe ih'.1, fun δ => ?_⟩
    exact .eqEffectReg (ok hc) μ (ih.2 δ)
      (.effReg (Or.inr (Or.inr ⟨Or.inl hc, rfl, Or.inl rfl⟩)) ihe (LTyRD16.set_seq _ _ _).symm)
      (ih'.2 δ)
  | eqEffectLab hc μ _ hM _ _ ih ihe ih' =>
    refine ⟨.eqEffectLab (ok hc) μ ih.1 hM ihe ih'.1, fun δ => ?_⟩
    exact .eqEffectLab (ok hc) μ (ih.2 δ) (by rw [LTyRD16.set_seq, LTyRD16.set_seq, hM])
      (.effLab (Or.inr (Or.inr ⟨Or.inr hc, rfl, Or.inr rfl⟩)) ihe (LTyRD16.set_seq _ _ _).symm
        (LTyRD16.set_seq _ _ _).symm) (ih'.2 δ)
  | law hc hl _ _ _ ihT ih ih' => exact .law (ok hc) hl (fun j hj => (ihT j hj).proof_der) ih.1 ih'.1
  | _ =>
    -- an equation rule: the same rule, from the first halves of the premises
    rule_by_tag SSA.Ref.CDerOnD16 <;> first
      | assumption
      | exact And.left (by assumption)
      | exact Or.inl ⟨by assumption, by decide, by decide⟩

section Statements

variable {R : Bool → CRuleD16 → Prop}

theorem CDerOnD16.proof_noThen {j : CJudgD16 T 𝓔} (h : CDerOnD16 Sg 𝓔 Ax R j) :
    CDerOnD16 Sg 𝓔 Ax (CRuleD16.NoThen R) j :=
  h.proof_thenOK.proof_der

theorem proof_cDer_iff_noThenD16 {j : CJudgD16 T 𝓔} :
    CDerD16 Sg 𝓔 Ax j ↔ CDerOnD16 Sg 𝓔 Ax (fun _ c => c ≠ .thenReg ∧ c ≠ .thenLab) j :=
  ⟨fun h => h.toOn.proof_noThen.mono fun _ c hc => by
    rcases hc with hc | ⟨_, rfl⟩ | ⟨_, _, rfl | rfl⟩
    · exact hc.2
    all_goals exact ⟨by decide, by decide⟩, CDerOnD16.toCDer⟩

variable {μ μ' : Mode} {l₀ l k : S.LTy} {L : LTyRD16 T.parts Γ l₀} {M : LTyRD16 T.parts Γ l}
  {t : CTmD16 T Γ l₀ (.lab l)}

section On

variable {R' : Bool → CRuleD16 → Prop} (H : StoupRules Sg 𝓔 Ax R') (hsub : ∀ b c, R b c → R' b c)

include H hsub in
theorem StoupRules.proof_noThen_sub : ∀ b c, CRuleD16.NoThen R b c → R' b c := by
  rintro b c (hc | ⟨rfl, rfl⟩ | ⟨h, rfl, rfl | rfl⟩)
  · exact hsub _ _ hc.1
  · exact H.gen _ rfl
  · exact H.eqEff (h.imp (hsub _ _) (hsub _ _)) _ rfl
  · exact H.eqEff (h.imp (hsub _ _) (hsub _ _)) _ rfl

end On

end Statements

end Ref

end SSA
