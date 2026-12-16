module

public import Silmaril.SSA.DesignatedRuns.Transfer.Defs

/-!
# Effect transfer in direct SC typing

Neel Krishnaswami's `ssa-v2`, `SC/Conc/Sound.lean` and `SoundRuns.lean`.
The typing cases below adapt his proof of `CDerOn.soundIn`. The separation
of effect transfer and the characterization are new. See the
[guide](../../../../docs/ssa/ssa-v2/designated-runs.md).
-/

public section

namespace SSA.DesignatedRuns.Proofs

open Nom SepAlg Designated.Ref Designated.SC
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes}
  {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩} {Es : EffSem I}
  {Sg : Specs I.toInterpretation} {𝓔 : CEffAlg T} {Ax : CAx T}
  {R : Bool → Ref.CRuleD16 → Prop}

/-- A single designated rule preserves safety and segment effects on typings
given the semantic premises. The two effect-equality rules require a separate
transfer argument. Only the read-only rule requires invariance. -/
theorem typing_step (𝒮 : Safety.Moded T Sg)
    (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
    (hL : ∀ a, I.mach.LocalAct a)
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) (hG : EffGens Es Sg 𝓔)
    {c : Ref.CRuleD16} {j : CJudg T 𝓔}
    (hRo : c = .roInv → ∀ μ, (𝒮.rel μ).RoInv Es)
    (hReg : c ≠ .eqEffectReg) (hLab : c ≠ .eqEffectLab)
    (h : CStep Sg 𝓔 Ax (TyMeaning 𝒮 Es) c j) : TyMeaning 𝒮 Es j := by
  -- the effect of a generator `g` before a continuation
  have gen : ∀ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {r : CTm T Γ ξ l .reg}
      {P : CAssn T Γ} {φ : Fx} (g ε : 𝓔.E Γ), (∀ π, 𝓔.pred π g → φ.has π) →
      CEffReg Es L r P (φ.both (𝓔.fx ε)) → CEffReg Es L r P (𝓔.fx (𝓔.seq g ε)) :=
    fun g ε hg h => h.subEff (𝓔.fx_gen g ε hg fun _ hπ => 𝓔.has_fx.2 hπ)
  -- the specification of a fresh action
  have hfr : ∀ f, Sg.fresh f → (Sg.sp f).Valid True := fun f hf a b h hh g w hj => by
    obtain ⟨O, h1, h2, h3⟩ := hSg f a b h hh g w hj
    refine ⟨O, h1, h2, fun o ho => ?_⟩
    obtain ⟨B, x, h', w', e1, e2, e3, e4, e5, e6⟩ := h3 o ho
    exact ⟨B, x, h', w', e1, e2, e3, e4, e5, fun _ => e6 hf⟩
  cases h with
  | stoup μ =>
    refine ⟨?_, CEffLab.stoup _⟩
    exact SafeRel.ValidLab.stoup (𝒮.rel μ).ret _
  | fst μ ih =>
    refine ⟨?_, CEffLab.fst ih.2⟩
    exact SafeRel.ValidLab.fst ih.1
  | snd μ ih =>
    refine ⟨?_, CEffLab.snd ih.2⟩
    exact SafeRel.ValidLab.snd ih.1
  | pair μ ih ih' =>
    refine ⟨?_, CEffLab.pair ih.2 ih'.2⟩
    exact SafeRel.ValidLab.pair ih.1 ih'.1
  | top μ =>
    refine ⟨?_, CEffLab.top⟩
    exact SafeRel.ValidLab.top
  | lam μ ih =>
    refine ⟨?_, CEffLab.lam ih.2⟩
    exact SafeRel.ValidLab.lam _ ih.1
  | fix ih ih' =>
    exact ⟨SafeRel.ValidLab.fix ((𝒮.rel .part).loop rfl) (𝒮.rel .part).seq ih.1 ih'.1,
      CEffLab.fix hW1 ih.2 ih'.2⟩
  | sletLab μ ih ih' =>
    refine ⟨?_, CEffLab.slet hW1 ih.2 ih'.2⟩
    exact SafeRel.ValidLab.slet (𝒮.rel μ).seq ih.1 ih'.1
  | subLab μ ih hM =>
    refine ⟨?_, CEffLab.sub ih.2 hM.sound.1 hM.sound.2⟩
    exact SafeRel.ValidLab.sub ih.1 hM.sound.1
  | narrowLab μ ih hL' =>
    refine ⟨?_, CEffLab.narrow ih.2 hL'.sound.1 hL'.sound.2⟩
    exact SafeRel.ValidLab.narrow (𝒮.rel μ).cons ih.1 hL'.sound.1
  | meet μ ih ih' =>
    refine ⟨?_, CEffLab.meet ih.2 ih'.2⟩
    exact SafeRel.ValidLab.meet ih.1 ih'.1
  | frameLab μ ih F =>
    refine ⟨?_, CEffLab.frame hW1 hL ih.2 F⟩
    exact SafeRel.ValidLab.frame (𝒮.rel μ).frame ih.1 F
  | exLab μ ih =>
    refine ⟨?_, CEffLab.ex hE hW1 ih.2⟩
    exact SafeRel.ValidLab.ex (𝒮.rel μ).forget (𝒮.rel μ).knMono ih.1
  | app μ ih v hφ =>
    refine ⟨?_, (CEffReg.app ih.2 v).subEff hφ⟩
    exact SafeRel.ValidReg.app ih.1 v
  | let_ μ ih =>
    refine ⟨?_, CEffReg.let_ (ih.2.subEff (𝓔.fx_wk _))⟩
    exact SafeRel.ValidReg.let_ ih.1
  | letpair μ ih =>
    refine ⟨?_, CEffReg.letpair (ih.2.subEff ((𝓔.fx_wk _).trans (𝓔.fx_wk _)))⟩
    exact SafeRel.ValidReg.letpair ih.1
  | case μ ih ih' =>
    refine ⟨?_, (CEffReg.case
      (ih.2.subEff ((𝓔.fx_wk _).trans (Fx.both_le_left _ _)))
      (ih'.2.subEff ((𝓔.fx_wk _).trans (Fx.both_le_right _ _)))).subEff (𝓔.fx_join _ _)⟩
    exact SafeRel.ValidReg.case ih.1 ih'.1
  | abort μ v =>
    refine ⟨?_, CEffReg.abort v⟩
    exact SafeRel.ValidReg.abort v
  | sletReg μ ih ih' =>
    refine ⟨?_, CEffReg.slet hW1 ih.2 ih'.2⟩
    exact SafeRel.ValidReg.slet (𝒮.rel μ).seq ih.1 ih'.1
  | conseq μ ih hP =>
    refine ⟨?_, ih.2.conseq hP⟩
    exact SafeRel.ValidReg.conseq ih.1 hP
  | narrowReg μ ih hL' =>
    refine ⟨?_, ih.2.narrow hL'.sound.1 hL'.sound.2⟩
    exact SafeRel.ValidReg.narrow (𝒮.rel μ).cons ih.1 hL'.sound.1
  | or μ ih ih' =>
    refine ⟨?_, ih.2.or ih'.2⟩
    exact SafeRel.ValidReg.or ih.1 ih'.1
  | bot μ =>
    refine ⟨?_, CEffReg.bot⟩
    exact SafeRel.ValidReg.bot
  | frameReg μ ih F =>
    refine ⟨?_, ih.2.frame hW1 hL F⟩
    exact SafeRel.ValidReg.frame (𝒮.rel μ).frame ih.1 F
  | exReg μ ih =>
    refine ⟨?_, CEffReg.ex hE hW1 (ih.2.subEff (𝓔.fx_wk _))⟩
    exact SafeRel.ValidReg.ex (𝒮.rel μ).forget (𝒮.rel μ).knMono ih.1
  | op μ v e ih =>
    refine ⟨?_, (CEffReg.op hW1 hL hI _ (hSg _) v e (g := 𝓔.fx (𝓔.act _ v.lg))
      (fun π hπ γ h hh D hD hhD => hG.act _ v.lg π (𝓔.has_fx.1 hπ) _ _ h hh D
        (supports_mono hD (supports_act v.lg γ)) hhD)
      (ih.2.subEff (𝓔.fx_wk _))).subEff (𝓔.fx_seq _ _)⟩
    exact SafeRel.ValidReg.op ((𝒮.rel μ).op _) v e ih.1
  | opFresh μ v e hf ih =>
    refine ⟨?_, (CEffReg.opFresh hW1 hL hI _ (hfr _ hf) v e (g := 𝓔.fx (𝓔.act _ v.lg))
      (fun π hπ γ h hh D hD hhD => hG.act _ v.lg π (𝓔.has_fx.1 hπ) _ _ h hh D
        (supports_mono hD (supports_act v.lg γ)) hhD)
      (ih.2.subEff (𝓔.fx_wk _))).subEff (𝓔.fx_seq _ _)⟩
    exact SafeRel.ValidReg.opFresh ((𝒮.rel μ).op _) hf v e ih.1
  | observe μ e hf ho ih =>
    refine ⟨?_, (CEffReg.observe hW1 hL e hf (g := 𝓔.fx 𝓔.observe)
      (fun π hπ γ hne h hh D hD hhD => hG.observe π (𝓔.has_fx.1 hπ) _ (hf γ hne) _ h hh D
        (supports_mono hD (supports_observe _ γ)) hhD)
      (ih.2.subEff (𝓔.fx_wk _))).subEff (𝓔.fx_seq _ _)⟩
    exact SafeRel.ValidReg.observe (𝒮.rel μ).observe e hf ho ih.1
  | fork hΦ hent hP ih ih' =>
    exact ⟨SafeRel.ValidReg.fork ((𝒮.rel .part).fork rfl) hP
        (ih.1.conseq (hΦ.and_ceil_entails hent)) ih'.1,
      (CEffReg.fork hW1 hP (ih.2.conseq (hΦ.and_ceil_entails hent))
        (ih'.2.subEff (𝓔.fx_wk _))).subEff
        (𝓔.fx_gen _ _ (𝓔.pred_fork) fun π hπ =>
          Fx.has_both.2 ⟨𝓔.has_fx.2 (𝓔.pred_par _ _ _ hπ).1, 𝓔.has_fx.2 (𝓔.pred_par _ _ _ hπ).2⟩)⟩
  | join ih =>
    exact ⟨SafeRel.ValidReg.join ((𝒮.rel .part).join rfl) ih.1,
      gen _ _ (fun π hπ => (𝓔.not_joinT π _ hπ).elim) CEffReg.none⟩
  | detach μ he ih =>
    refine ⟨?_, gen _ _ (fun π => 𝓔.pred_detach π _) (CEffReg.detach hW1 he ih.2)⟩
    exact SafeRel.ValidReg.detach (𝒮.rel μ).detach he ih.1
  | newlock μ hR hH ih =>
    refine ⟨?_, gen _ _ 𝓔.pred_newlock (CEffReg.newlock hW1 hR (ih.2.subEff (𝓔.fx_wk _)))⟩
    exact SafeRel.ValidReg.newlock (𝒮.rel μ).newlock hR hH ih.1
  | acquire μ hb ih =>
    refine ⟨?_, gen _ _ (fun π hπ => (𝓔.not_acquire π _ hπ).elim) CEffReg.none⟩
    exact SafeRel.ValidReg.acquire (𝒮.rel μ).acquire hb ih.1
  | acquire1 μ hb ih =>
    refine ⟨?_, gen _ _ (fun π hπ => (𝓔.not_acquire1 π _ hπ).elim) CEffReg.none⟩
    exact SafeRel.ValidReg.acquire (𝒮.rel μ).acquire hb ih.1
  | release μ hH ih =>
    refine ⟨?_, gen _ _ (fun π => 𝓔.pred_release π _) (CEffReg.release hW1 ih.2)⟩
    exact SafeRel.ValidReg.release (𝒮.rel μ).release hH ih.1
  | destroy μ ih =>
    refine ⟨?_, gen _ _ (fun π => 𝓔.pred_destroy π _) (CEffReg.destroy hW1 ih.2)⟩
    exact SafeRel.ValidReg.destroy (𝒮.rel μ).destroy ih.1
  | subEffectReg μ ih hle =>
    refine ⟨?_, ih.2.subEff (𝓔.fx_le hle)⟩
    exact ih.1
  | thenReg μ ih δ =>
    refine ⟨?_, (ih.2.then_ (𝓔.fx δ)).subEff (𝓔.fx_seq _ _)⟩
    exact SafeRel.ValidReg.then_ (𝒮.rel μ).cons ih.1 _
  | thenLab μ ih δ =>
    refine ⟨?_, ih.2.then_ (𝓔.fx δ)⟩
    exact SafeRel.ValidLab.then_ (𝒮.rel μ).cons ih.1 (𝓔.fx δ)
  | roInv μ ih hro F' F δ =>
    refine ⟨?_, (ih.2.roInv hW1 hL hro (𝓔.fx δ)).subEff (𝓔.fx_seq _ _)⟩
    exact hRo rfl μ ih.1 ih.2 hro (𝓔.fx δ)
  | fixTotal ρ hρ hwf ih ih' =>
    exact ⟨SafeRel.ValidLab.fixT ((𝒮.rel .tot).loopT rfl) (𝒮.rel .tot).seq
      (𝒮.rel .tot).knMono ρ hρ hwf ih.1 ih'.1, CEffLab.fixTotal hE hW1 ρ hρ ih.2 ih'.2⟩
  | forgetLab ih => exact ⟨𝒮.forgetLab ih.1, ih.2⟩
  | forgetReg ih => exact ⟨𝒮.forgetReg ih.1, ih.2⟩
  | forkTotal hΦ hent hP hH ih ih' =>
    exact ⟨SafeRel.ValidReg.forkT ((𝒮.rel .tot).forkT rfl) hP hH
        (ih.1.conseq (hΦ.and_ceil_entails hent)) ih'.1,
      (CEffReg.forkObs hW1 hP (ih.2.conseq (hΦ.and_ceil_entails hent))
        (ih'.2.subEff (𝓔.fx_wk _))).subEff
        (𝓔.fx_gen _ _ (𝓔.pred_fork) fun π hπ =>
          Fx.has_both.2 ⟨𝓔.has_fx.2 (𝓔.pred_par _ _ _ hπ).1, 𝓔.has_fx.2 (𝓔.pred_par _ _ _ hπ).2⟩)⟩
  | joinTotal hb ih =>
    exact ⟨SafeRel.ValidReg.joinT ((𝒮.rel .tot).joinT rfl) hb ih.1,
      gen _ _ (fun π hπ => (𝓔.not_joinT π _ hπ).elim) CEffReg.none⟩
  | eqEffectReg => exact (hReg rfl).elim
  | eqEffectLab => exact (hLab rfl).elim
  | _ => exact True.intro

private theorem typing_aux (𝒮 : Safety.Moded T Sg)
    (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
    (hL : ∀ a, I.mach.LocalAct a)
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) (hG : EffGens Es Sg 𝓔)
    (hRo : ∀ b, R b .roInv → ∀ μ, (𝒮.rel μ).RoInv Es) (hk : Transfer Sg 𝓔 Ax R Es)
    {j : CJudg T 𝓔} (h : CDerOn Sg 𝓔 Ax R j) : TyMeaning 𝒮 Es j := by
  refine CDerOn.induction_step (motive := TyMeaning 𝒮 Es) ?_ h
  intro c j hc hstep
  by_cases hr : c = .eqEffectReg
  · subst c
    cases hstep with
    | eqEffectReg μ h₀ he h₁ => exact ⟨h₀.2.1, hk.reg hc h₀.1 he.1 h₁.1 h₁.2.2⟩
  by_cases hl : c = .eqEffectLab
  · subst c
    cases hstep with
    | eqEffectLab μ h₀ hM he h₁ =>
      refine ⟨?_, hk.lab hc h₀.1 hM he.1 h₁.1 h₁.2.2⟩
      exact SafeRel.ValidLab.sub h₀.2.1 fun γ e => (LTyR.at_eq_of_set_eq hM γ e).superset
  exact typing_step 𝒮 hE hI hW1 hL hSg hG (fun he => hRo _ (he ▸ hc)) hr hl
    (CStep.mono (fun _ h => h.2) hstep)

/-- In any moded safety relation with the read-only clause, soundness of
all derivable typings (safety and effect) is equivalent to inner effect
transfer at the two equality rules. No transfer to SC is required. -/
theorem typing_iff (𝒮 : Safety.Moded T Sg)
    (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hL : ∀ a, I.mach.LocalAct a) (hS : ∀ f, (Sg.sp f).Valid (Sg.fresh f))
    (hG : EffGens Es Sg 𝓔) (hRo : ∀ b, R b .roInv → ∀ μ, (𝒮.rel μ).RoInv Es) :
    (∀ j : CJudg T 𝓔, j.IsTy → CDerOn Sg 𝓔 Ax R j → j.SafeIn 𝒮 ∧ j.Eff Es) ↔
      Transfer Sg 𝓔 Ax R Es := by
  constructor
  · intro h
    exact ⟨fun hc h₀ he h₁ _ => (h _ (by trivial) (.eqEffectReg hc _ h₀ he h₁)).2,
      fun hc h₀ hM he h₁ _ => (h _ (by trivial) (.eqEffectLab hc _ h₀ hM he h₁)).2⟩
  · intro hk j hj h
    have ht := typing_aux 𝒮 hE hI hW hL hS hG hRo hk h
    cases j with
    | reg | lab => exact ht
    | eqReg | eqLab => exact hj.elim

/-- Characterize typing soundness for K3 with segment effects. The induction
uses run validity in partial mode and SC total safety in total mode. -/
theorem runs_iff (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hL : ∀ a, I.mach.LocalAct a) (hS : ∀ f, (Sg.sp f).Valid (Sg.fresh f))
    (hG : EffGens Es Sg 𝓔) :
    (∀ j : CJudg T 𝓔, j.IsTy → CDerOn Sg 𝓔 Ax R j →
      j.SafeIn (scRunsSafety hE hI hW hL hS) ∧ j.Eff Es) ↔ Transfer Sg 𝓔 Ax R Es := by
  apply typing_iff _ hE hI hW hL hS hG
  intro _ _ μ
  cases μ with
  | part => exact scRuns_roInv hW
  | tot => exact scTot_roInv hW

end SSA.DesignatedRuns.Proofs
