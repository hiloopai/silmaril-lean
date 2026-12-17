module

public import Silmaril.SSA.RunEffectRules.Composition.Thms
public import Silmaril.SSA.RunEffectRules.Invariance.Thms
public import Silmaril.SSA.RunEffectRules.Generators.Thms
public import Silmaril.SSA.KrishnaswamiEffectGen.Conc.EffOrderGen.Thms
public import Silmaril.SSA.RunJudgments.Transfer.Thms
public import Silmaril.SSA.KrishnaswamiRunEffects.Compatibility.Thms
public import Silmaril.SSA.KrishnaswamiRunEffects.Conc.EffOrderRules.Thms
public import Silmaril.SSA.RunEffects.Frame.Thms

/-! Adapt the typing cases of Neel Krishnaswami's SC/Conc/Sound to
the exit and tree clauses of invariant safety §7.1. -/

public section

namespace SSA.RunEffects.Judgment.Proofs

open SSA.Designated SSA.Designated.Ref SSA.Designated.SC
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes}
  {W : Type} [NomSepAlg A W] {I : Model A 𝒟 W} {T : ThrModel I.toInterpretation 𝒩}
  {Γ : Ctx S} {ξ : Comp Γ} {l k : S.LTy}

private theorem weak {L : LTyR T.parts Γ l} {r : CTm T Γ ξ l .reg}
    {P : CAssn T Γ} {δ φ : Fx} (h : Reserved.CEffReg L r P δ) (le : δ.le φ) :
    Reserved.CEffReg L r P φ := fun π hp => h π (le.has hp)

variable {Sg : Specs I.toInterpretation} {𝓔 : CEffAlg T} {Ax : CAx T}
  {c : SSA.Ref.CRuleD16} {a : CJudg T 𝓔}

private theorem both_eq {g δ : Fx} (le : g.le δ) : g.both δ = δ := by
  rcases g with ⟨a,b,c⟩
  rcases δ with ⟨x,y,z⟩
  have eq {p q : Prop} (h : q → p) : (p ∧ q) = q := propext ⟨And.right, fun t => ⟨h t,t⟩⟩
  change Fx.mk (a ∧ x) (b ∧ y) (c ∧ z) = _
  rw [eq le.1, eq le.2.1, eq le.2.2]

private theorem seq_check {r : CTm T Γ ξ l .reg} {g ε : 𝓔.E Γ}
    (ok : RegionSeq r (𝓔.fx (𝓔.seq g ε))) :
    RegionSeq r ((𝓔.fx g).both (𝓔.fx (𝓔.seq g ε))) := by
  rw [both_eq ((Fx.both_le_left _ _).trans (𝓔.fx_seq g ε))]
  exact ok

variable (he : I.mach.Equivariant) (hi : I.mach.NoInvent)
  (hw : NomSepAlg.W1 A W) (hl : ∀ a, I.mach.LocalAct a)
  (h0 : ∀ a w, I.mach.step a w ≠ some ∅)
  (spec : ∀ f, (Sg.sp f).Valid (Sg.fresh f))
include he hi hw hl h0 spec

theorem typing_step (act : 𝓔.ActValid) (h : RunOrder.Ref.CStep Sg.lift 𝓔 Ax Meaning c a)
    (check : Guard c a) (ty : a.IsTy) : Meaning a := by
  let 𝒮 := scRunsSafety (T := T) he hi hw hl spec
  have sg := EffGens.std he hi hw hl spec 𝓔 act
  have fresh : ∀ f, Sg.fresh f → (Sg.sp f).Valid True := fun f hf a b h hh g w hj => by
    obtain ⟨O, h1, h2, h3⟩ := spec f a b h hh g w hj
    refine ⟨O,h1,h2,fun o ho => ?_⟩
    obtain ⟨B,x,h',w',e1,e2,e3,e4,e5,e6⟩ := h3 o ho
    exact ⟨B,x,h',w',e1,e2,e3,e4,e5,fun _ => e6 hf⟩
  have gen : ∀ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {r : CTm T Γ ξ l .reg}
      {P : CAssn T Γ} {φ : Fx} (g ε : 𝓔.E Γ), (∀ π, 𝓔.pred π g → φ.has π) →
      Reserved.CEffReg L r P (φ.both (𝓔.fx ε)) → Reserved.CEffReg L r P (𝓔.fx (𝓔.seq g ε)) :=
    fun g ε hg h => weak h (𝓔.fx_gen g ε hg fun _ hπ => 𝓔.has_fx.2 hπ)
  cases h with
  | stoup μ =>
    refine ⟨?_, (Reserved.Lab.stoup _).2⟩
    let safe := 𝒮.rel μ
    cases μ <;> exact SafeRel.ValidLab.stoup safe.ret _
  | fst μ ht =>
    exact ⟨SafeRel.ValidLab.fst ht.1, Reserved.CEffLab.author_iff.mpr
      (CEffLabR.fst (Reserved.CEffLab.author_iff.mp ht.2))⟩
  | snd μ ht =>
    exact ⟨SafeRel.ValidLab.snd ht.1, Reserved.CEffLab.author_iff.mpr
      (CEffLabR.snd (Reserved.CEffLab.author_iff.mp ht.2))⟩
  | pair μ ht hs =>
    exact ⟨SafeRel.ValidLab.pair ht.1 hs.1, Reserved.CEffLab.author_iff.mpr
      (CEffLabR.pair (Reserved.CEffLab.author_iff.mp ht.2) (Reserved.CEffLab.author_iff.mp hs.2))⟩
  | top μ => exact ⟨SafeRel.ValidLab.top, fun _ _ e => e.elim⟩
  | lam μ hr => exact Reserved.Reg.lam hr
  | fix ht hs => exact fix_of_guard he hi hw hl check ht hs
  | sletLab μ ht hs =>
    simp only [Guard] at check
    refine ⟨?_, (sletLab_of_guard he hi hw hl check (Reserved.Lab.toPart ht) (Reserved.Lab.toPart hs)).2⟩
    let safe := 𝒮.rel μ
    cases μ <;> exact SafeRel.ValidLab.slet safe.seq ht.1 hs.1
  | subLab μ ht sub => exact Reserved.Lab.subEntry ht sub.sound.1 sub.sound.2
  | narrowLab μ ht sub => exact Reserved.Lab.narrow ht sub.sound.1 sub.sound.2
  | meet μ ht hs => exact Reserved.Lab.meet ht hs
  | frameLab μ ht F => exact Reserved.Lab.frame hw F ht
  | exLab μ ht => exact Reserved.Lab.ex hw he ht
  | app μ ht v le => exact (Reserved.Lab.app ht v).subEff le
  | let_ μ hr =>
    exact ⟨SafeRel.ValidReg.let_ hr.1, Reserved.CEffReg.author_iff.mpr
      (CEffRegR.let_ ((Reserved.CEffReg.author_iff.mp hr.2).subEff (𝓔.fx_wk _)))⟩
  | letpair μ hr =>
    exact ⟨SafeRel.ValidReg.letpair hr.1, Reserved.CEffReg.author_iff.mpr
      (CEffRegR.letpair ((Reserved.CEffReg.author_iff.mp hr.2).subEff ((𝓔.fx_wk _).trans (𝓔.fx_wk _))))⟩
  | case μ hr hs =>
    exact ⟨SafeRel.ValidReg.case hr.1 hs.1, Reserved.CEffReg.author_iff.mpr ((CEffRegR.case
      ((Reserved.CEffReg.author_iff.mp hr.2).subEff ((𝓔.fx_wk _).trans (Fx.both_le_left _ _)))
      ((Reserved.CEffReg.author_iff.mp hs.2).subEff ((𝓔.fx_wk _).trans (Fx.both_le_right _ _)))).subEff
      (𝓔.fx_join _ _))⟩
  | abort μ v => exact ⟨SafeRel.ValidReg.abort v, Reserved.CEffReg.author_iff.mpr (CEffRegR.abort v)⟩
  | sletReg μ ht hr =>
    simp only [Guard] at check
    refine ⟨?_, (sletReg_of_guard he hi hw hl check (Reserved.Lab.toPart ht) (Reserved.Reg.toPart hr)).2⟩
    let safe := 𝒮.rel μ
    cases μ <;> exact SafeRel.ValidReg.slet safe.seq ht.1 hr.1
  | conseq μ hr sub => exact Reserved.Reg.conseq hr sub
  | narrowReg μ hr sub => exact Reserved.Reg.narrow hr sub.sound.1 sub.sound.2
  | or μ hr hs => exact Reserved.Reg.or hr hs
  | bot μ => exact ⟨SafeRel.ValidReg.bot, Reserved.CEffReg.author_iff.mpr CEffRegR.bot⟩
  | frameReg μ hr F => exact Reserved.Reg.frame hw F hr
  | exReg μ hr => exact Reserved.Reg.ex hw he (Reserved.Reg.subEff hr (𝓔.fx_wk _))
  | op μ _ v e _ exch hpost =>
    have hr := Reserved.Reg.conseq hpost (Spec.lift_post_entails exch)
    simp only [Guard] at check
    refine ⟨?_, ?_⟩
    · let safe := 𝒮.rel μ
      cases μ <;> exact SafeRel.ValidReg.op (safe.op _) v e hr.1
    · apply weak (op he hi hw hl h0 _ v e (spec _) (g := 𝓔.fx (𝓔.act _ v.lg))
        (fun π tag γ h hh D env known => sg.act _ v.lg π (𝓔.has_fx.1 tag) _ _ h hh D
          (supports_mono env (supports_act v.lg γ)) known)
        (seq_check check)
        (weak hr.2 ((𝓔.fx_wk _).trans ((Fx.both_le_right _ _).trans (𝓔.fx_seq _ _)))))
      exact Fx.le_iff.mpr fun π hp => Fx.has_both.mpr ⟨(Fx.has_both.mp ((𝓔.fx_seq _ _).has hp)).1,hp⟩
  | opFresh μ _ v e hf _ exch hpost =>
    have hr := Reserved.Reg.conseq hpost (Spec.lift_post_entails_fresh exch)
    simp only [Guard] at check
    refine ⟨?_, ?_⟩
    · let safe := 𝒮.rel μ
      cases μ <;> exact SafeRel.ValidReg.opFresh (safe.op _) hf v e hr.1
    · apply weak (opFresh he hi hw hl h0 _ v e (fresh _ hf) (g := 𝓔.fx (𝓔.act _ v.lg))
        (fun π tag γ h hh D env known => sg.act _ v.lg π (𝓔.has_fx.1 tag) _ _ h hh D
          (supports_mono env (supports_act v.lg γ)) known)
        (seq_check check)
        (weak hr.2 ((𝓔.fx_wk _).trans ((Fx.both_le_right _ _).trans (𝓔.fx_seq _ _)))))
      exact Fx.le_iff.mpr fun π hp => Fx.has_both.mpr ⟨(Fx.has_both.mp ((𝓔.fx_seq _ _).has hp)).1,hp⟩
  | observe μ e hf ho hr =>
    simp only [Guard] at check
    refine ⟨?_, ?_⟩
    · let safe := 𝒮.rel μ
      cases μ <;> exact SafeRel.ValidReg.observe safe.observe e hf ho hr.1
    · apply weak (observe he hi hw hl h0 e hf (g := 𝓔.fx 𝓔.observe)
        (fun π tag γ ne h hh D env known => sg.observe π (𝓔.has_fx.1 tag) _ (hf γ ne) _ h hh D
          (supports_mono env (supports_observe _ γ)) known)
        (seq_check check)
        (weak hr.2 ((𝓔.fx_wk _).trans ((Fx.both_le_right _ _).trans (𝓔.fx_seq _ _)))))
      exact Fx.le_iff.mpr fun π hp => Fx.has_both.mpr ⟨(Fx.has_both.mp ((𝓔.fx_seq _ _).has hp)).1,hp⟩
  | fork hΦ hent hP hc hr =>
    refine ⟨SafeRel.ValidReg.fork ((𝒮.rel .part).fork rfl) hP
      (hc.1.conseq (hΦ.and_ceil_entails hent)) hr.1, ?_⟩
    have child := Reserved.Reg.conseq hc (hΦ.and_ceil_entails hent)
    refine weak (Reserved.CEffReg.author_iff.mpr (CEffRegR.fork he hi hw hl hP
      (Reserved.CEffReg.author_iff.mp child.2) child.1
      (Reserved.CEffReg.author_iff.mp (weak hr.2 (𝓔.fx_wk _))))) ?_
    exact 𝓔.fx_gen _ _ 𝓔.pred_fork fun π hp =>
      Fx.has_both.mpr ⟨𝓔.has_fx.2 (𝓔.pred_par _ _ _ hp).1,𝓔.has_fx.2 (𝓔.pred_par _ _ _ hp).2⟩
  | join hr =>
    exact ⟨SafeRel.ValidReg.join ((𝒮.rel .part).join rfl) hr.1,
      gen _ _ (fun π hp => (𝓔.not_joinT π _ hp).elim) (Reserved.CEffReg.author_iff.mpr CEffRegR.none)⟩
  | detach μ empty hr =>
    refine ⟨?_, gen _ _ (fun π => 𝓔.pred_detach π _)
      (Reserved.CEffReg.author_iff.mpr (CEffRegR.detach he hi hw hl empty (Reserved.CEffReg.author_iff.mp hr.2)))⟩
    let safe := 𝒮.rel μ
    cases μ <;> exact SafeRel.ValidReg.detach safe.detach empty hr.1
  | newlock μ prec hH hr =>
    refine ⟨?_, gen _ _ 𝓔.pred_newlock
      (Reserved.CEffReg.author_iff.mpr (CEffRegR.newlock he hi hw hl prec (Reserved.CEffReg.author_iff.mp (weak hr.2 (𝓔.fx_wk _)))))⟩
    let safe := 𝒮.rel μ
    cases μ <;> exact SafeRel.ValidReg.newlock safe.newlock prec hH hr.1
  | acquire μ hb hr =>
    refine ⟨?_, gen _ _ (fun π hp => (𝓔.not_acquire π _ hp).elim)
      (Reserved.CEffReg.author_iff.mpr CEffRegR.none)⟩
    let safe := 𝒮.rel μ
    cases μ <;> exact SafeRel.ValidReg.acquire safe.acquire hb hr.1
  | acquire1 μ hb hr =>
    refine ⟨?_, gen _ _ (fun π hp => (𝓔.not_acquire1 π _ hp).elim)
      (Reserved.CEffReg.author_iff.mpr CEffRegR.none)⟩
    let safe := 𝒮.rel μ
    cases μ <;> exact SafeRel.ValidReg.acquire safe.acquire hb hr.1
  | release μ hH hr =>
    refine ⟨?_, gen _ _ (fun π => 𝓔.pred_release π _)
      (Reserved.CEffReg.author_iff.mpr (CEffRegR.release he hi hw hl (Reserved.CEffReg.author_iff.mp hr.2)))⟩
    let safe := 𝒮.rel μ
    cases μ <;> exact SafeRel.ValidReg.release safe.release hH hr.1
  | destroy μ hr =>
    refine ⟨?_, gen _ _ (fun π => 𝓔.pred_destroy π _)
      (Reserved.CEffReg.author_iff.mpr (CEffRegR.destroy he hi hw hl (Reserved.CEffReg.author_iff.mp hr.2)))⟩
    let safe := 𝒮.rel μ
    cases μ <;> exact SafeRel.ValidReg.destroy safe.destroy hr.1
  | subEffectReg μ hr le => exact Reserved.Reg.subEff hr (𝓔.fx_le le)
  | thenReg μ hr δ =>
    refine ⟨?_, Reserved.CEffReg.author_iff.mpr
      (((Reserved.CEffReg.author_iff.mp hr.2).then_ (𝓔.fx δ)).subEff (𝓔.fx_seq _ _))⟩
    let safe := 𝒮.rel μ
    cases μ <;> exact SafeRel.ValidReg.then_ safe.cons hr.1 _
  | thenLab μ ht δ =>
    refine ⟨?_, Reserved.CEffLab.author_iff.mpr ((Reserved.CEffLab.author_iff.mp ht.2).then_ (𝓔.fx δ))⟩
    let safe := 𝒮.rel μ
    cases μ <;> exact SafeRel.ValidLab.then_ safe.cons ht.1 _
  | roInv μ hr ro F' F free δ =>
    cases μ with
    | part =>
      exact (Reserved.Reg.roInv hw (.inl (free rfl)) hr (𝓔.has_fx.mpr ro) (𝓔.fx δ)).subEff (𝓔.fx_seq _ _)
    | tot =>
      exact (total_invariant hw (check rfl) hr (𝓔.fx δ)).subEff (𝓔.fx_seq _ _)
  | fixTotal ρ perm wf ht hs =>
    exact ⟨SafeRel.ValidLab.fixT ((𝒮.rel .tot).loopT rfl) (𝒮.rel .tot).seq (𝒮.rel .tot).knMono
      ρ perm wf ht.1 hs.1, (fixRank_of_guard he hi hw hl ρ perm check
        (Reserved.Lab.toPart ht) (Reserved.Lab.toPart hs)).2⟩
  | forgetLab ht => exact Reserved.Lab.toPart ht
  | forgetReg hr => exact Reserved.Reg.toPart hr
  | forkTotal hΦ hent hP hH hc hr =>
    refine ⟨SafeRel.ValidReg.forkT ((𝒮.rel .tot).forkT rfl) hP hH
      (hc.1.conseq (hΦ.and_ceil_entails hent)) hr.1, ?_⟩
    have child := Reserved.Reg.conseq (Reserved.Reg.toPart hc) (hΦ.and_ceil_entails hent)
    refine weak (Reserved.CEffReg.author_iff.mpr (CEffRegR.forkObs he hi hw hl hP
      (Reserved.CEffReg.author_iff.mp child.2) child.1
      (Reserved.CEffReg.author_iff.mp (weak hr.2 (𝓔.fx_wk _))))) ?_
    exact 𝓔.fx_gen _ _ 𝓔.pred_fork fun π hp =>
      Fx.has_both.mpr ⟨𝓔.has_fx.2 (𝓔.pred_par _ _ _ hp).1,𝓔.has_fx.2 (𝓔.pred_par _ _ _ hp).2⟩
  | joinTotal hb hr =>
    exact ⟨SafeRel.ValidReg.joinT ((𝒮.rel .tot).joinT rfl) hb hr.1,
      gen _ _ (fun π hp => (𝓔.not_joinT π _ hp).elim) (Reserved.CEffReg.author_iff.mpr CEffRegR.none)⟩
  | eqEffectReg μ hr eq hs => exact ⟨hr.1, (effReg_iff hw eq).mpr hs.2⟩
  | eqEffectLab μ ht same eq hs =>
    exact ⟨SafeRel.ValidLab.sub ht.1 fun γ e => (LTyR.at_eq_of_set_eq same γ e).superset,
      (effLab_iff hw eq).mpr hs.2⟩
  | _ => exact False.elim ty

end SSA.RunEffects.Judgment.Proofs
