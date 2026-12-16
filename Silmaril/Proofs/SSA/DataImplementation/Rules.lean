module

public import Silmaril.SSA.DataImplementation.Rules.Defs
import Silmaril.Proofs.SSA.DataImplementation.Calls
import Silmaril.Proofs.SSA.DataImplementation.Location

/-!
Neel Krishnaswami's §7.1 over distinct signatures. Adapt the induction
of ImplementationMaps, decoding variant measures and aligning fresh binders.
-/

public section

namespace SSA.Ref.DataImplementation.Proofs

open Nom
open ImplementationMaps (assn_ext)

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S T : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {F : Image S T} {I : Model 𝔸 S W} {J : Model 𝔸 T W} {V : Values F I J}
  {E : EffAlg I} {D : EffAlg J} {G : Effects V E D} {C : Calls F J} {U : Specs I} {Z : Specs J}

private theorem congr_op (H : Rules G C U Z) {Γ l f} {L : LTyR J (F.ctx Γ) l}
    {v w : Tm S .pure Γ (S.esrc f)} (e : Tm S .pure Γ (U.sp f).G)
    {r s : RTm J (F.ty (S.etrg f) :: F.ctx Γ) l .reg} {P : Assn J (F.ctx Γ)}
    (hv : I.ValEq v w) (hr : Der Z D (.eqReg L.wk r s ((V.assn ((U.sp f).postAt v e)).star P.wk))) :
    Der Z D (.eqReg L ((C f).run (F.value v) r) ((C f).run (F.value w) s)
      ((V.assn ((U.sp f).preAt v e)).star P)) := by
  have hp : (U.sp f).preAt w e = (U.sp f).preAt v e :=
    assn_ext fun γ => by simp only [Spec.preAt, hv γ]
  have hq : (U.sp f).postAt w e = (U.sp f).postAt v e :=
    assn_ext fun γ => by simp only [Spec.postAt, hv γ.1]
  have hw := H.act w e
  rw [hp, hq] at hw
  exact congrCall (H.act v e) hw (V.valEq hv) hr

set_option maxHeartbeats 6000000 in
theorem preserve (H : Rules G C U Z) {j : Judg I E} (d : Der U E j) :
    Der Z D (G.judgement C j) := by
  induction d <;>
    simp only [Effects.judgement, RTm.choice, RTm.havoc, Values.term, Values.label,
      RTm.wk, RTm.subst₁, RTm.subst₂, RTm.substTop, V.term_ren, V.term_subst, V.term_ssubst,
      F.sub_id, F.sub_wk, F.sub_cons, F.sub_pair, Image.value, Image.var, F.value_ren,
      F.ren_lift, F.ren_wk, F.ren_swap, V.and, V.or, V.emp, V.star, V.ex, V.assn_ren,
      V.wk, V.assn_subst, V.bot, V.eqTop, V.pairTop, V.inlTop, V.inrTop, V.fresh, V.fresh₂,
      V.label_wk, V.label_ex, V.label_star, V.label_and, V.label_meet, V.label_lower,
      V.label_seq, V.label_set, V.label_subst, G.one, V.assn_substS, G.wk, G.seq, G.join,
      G.new, G.inhale, G.exhale, G.observe, G.par, ← G.fx] at *
  case stoup => exact .stoup
  case fst _ ih => exact .fst ih
  case snd _ ih => exact .snd ih
  case pair _ _ ih ih' => exact .pair ih ih'
  case top => exact .top
  case lam _ ih => exact .lam ih
  case fix _ _ ih ih' => exact .fix ih ih'
  case sletLab _ _ ih ih' => exact .sletLab ih ih'
  case subLab _ hM ih => exact .subLab ih (V.subtype hM)
  case narrowLab _ hL ih => exact .narrowLab ih (V.subtype hL)
  case meet _ _ ih ih' => exact .meet ih ih'
  case exLab _ ih => exact .exLab ih
  case frameLab _ Z ih => exact .frameLab ih (V.assn Z)
  case eqEffectLab _ hM _ _ ih ihe ih' => exact .eqEffectLab ih (V.label_mask hM) ihe ih'
  case thenLab _ φ ih => exact .thenLab ih φ
  case forgetLab _ ih => exact .forgetLab ih
  case fixTotal O _ _ _ _ ρ hρ hwf _ _ ih ih' =>
    exact .fixTotal _ _ (InvImage.wf (V.ty O) hwf) ih ih'
  case app _ v ih hφ => exact .app ih (F.value v) hφ
  case let_ _ ih => exact .let_ ih
  case letpair _ ih => exact .letpair ih
  case op v e _ _ ε _ ih => exact typed (H.act v e) ih
  case opFresh v e _ _ ε hf _ ih => exact typedFresh (H.act v e) hf ih
  case case _ _ ih ih' => exact .case ih ih'
  case abort v => exact .abort (F.value v)
  case sletReg _ _ ih ih' => exact .sletReg ih ih'
  case conseq _ hP ih => exact .conseq ih (V.entails hP)
  case narrowReg _ hL ih => exact .narrowReg ih (V.subtype hL)
  case or _ _ ih ih' => exact .or ih ih'
  case exReg _ ih => exact .exReg ih
  case bot => exact .bot
  case frameReg _ Z ih => exact .frameReg ih (V.assn Z)
  case inhale _ ih => exact .inhale ih
  case exhale e hdet _ ih => exact .exhale (F.value e) (V.determinate hdet) ih
  case observe e hfun _ ih => exact .observe (F.value e) (V.functional hfun) ih
  case new _ ih => exact Location.new V.loc ih
  case par _ _ t₁ t₂ _ ih₁ ih₂ ih => exact .par ih₁ ih₂ (H.thread t₁) (H.thread t₂) ih
  case subEffectReg _ hle ih => exact .subEffectReg ih (G.le hle)
  case eqEffectReg _ _ _ ih ihe ih' => exact .eqEffectReg ih ihe ih'
  case thenReg _ δ ih => exact .thenReg ih (G.send δ)
  case roInv _ hro Z' Z δ ih => exact .roInv ih ((G.pred _ _).2 hro) (V.assn Z') (V.assn Z) (G.send δ)
  case forgetReg _ ih => exact .forgetReg ih
  case inhaleTotal hav _ ih => exact .inhaleTotal (V.avail hav) ih
  case refillTotal e hdet hroom _ ih => exact .refillTotal (F.value e) (V.determinate hdet) (V.room hroom) ih
  case newInhaleTotal hav _ ih => exact Location.newInhaleTotal V.loc (V.availNu hav) ih
  case reflReg _ ih => exact .reflReg ih
  case symmReg _ ih => exact .symmReg ih
  case transReg _ _ ih ih' => exact .transReg ih ih'
  case conseqEq _ hP ih => exact .conseqEq ih (V.entails hP)
  case narrowEq _ hL ih => exact .narrowEq ih (V.subtype hL)
  case orEq _ _ ih ih' => exact .orEq ih ih'
  case exEq _ ih => exact .exEq ih
  case botEq r r' => exact .botEq (V.term C r) (V.term C r')
  case frameEq _ Z ih => exact .frameEq ih (V.assn Z)
  case effEq _ hL ih => exact .effEq ih (V.label_mask hL)
  case reflLab _ ih => exact .reflLab ih
  case symmLab _ ih => exact .symmLab ih
  case transLab _ _ ih ih' => exact .transLab ih ih'
  case subEq _ hM ih => exact .subEq ih (V.subtype hM)
  case narrowEqLab _ hL ih => exact .narrowEqLab ih (V.subtype hL)
  case frameEqLab _ Z ih => exact .frameEqLab ih (V.assn Z)
  case effEqLab _ hL hM ih => exact .effEqLab ih (V.label_mask hL) (V.label_mask hM)
  case congFst _ ih => exact .congFst ih
  case congSnd _ ih => exact .congSnd ih
  case congPair _ _ ih ih' => exact .congPair ih ih'
  case congLam _ ih => exact .congLam ih
  case congFix _ _ ih ih' => exact .congFix ih ih'
  case congSletLab _ _ ih ih' => exact .congSletLab ih ih'
  case congApp _ hv ih => exact .congApp ih (V.valEq hv)
  case congLet hv _ ih => exact .congLet (V.valEq hv) ih
  case congLetpair hv _ ih => exact .congLetpair (V.valEq hv) ih
  case congOp e Z _ _ hv _ ih => exact congr_op H e hv ih
  case congCase hv _ _ ih ih' => exact .congCase (V.valEq hv) ih ih'
  case congSletReg _ _ ih ih' => exact .congSletReg ih ih'
  case congInhale _ ih => exact .congInhale ih
  case congExhale e hdet _ ih => exact .congExhale (F.value e) (V.determinate hdet) ih
  case congObserve e hfun _ ih => exact .congObserve (F.value e) (V.functional hfun) ih
  case congNew _ ih => exact Location.congNew V.loc ih
  case andBeta1 _ _ ih ih' => exact .andBeta1 ih ih'
  case andBeta2 _ _ ih ih' => exact .andBeta2 ih ih'
  case andEta _ _ ih ih' => exact .andEta ih ih'
  case topEta _ _ ih ih' => exact .topEta ih ih'
  case arrEta _ _ ih' ih => exact .arrEta ih ih'
  case stoupBetaLab _ _ ih ih' => exact .stoupBetaLab ih ih'
  case arrBeta _ _ ih ih' => exact .arrBeta ih ih'
  case letBeta _ _ ih ih' => exact .letBeta ih ih'
  case prodBeta _ _ ih ih' => exact .prodBeta ih ih'
  case prodEta _ _ ih ih' => exact .prodEta ih ih'
  case sumBetaL _ _ ih ih' => exact .sumBetaL ih ih'
  case sumBetaR _ _ ih ih' => exact .sumBetaR ih ih'
  case sumEta _ _ ih ih' => exact .sumEta ih ih'
  case stoupBetaReg _ _ ih ih' => exact .stoupBetaReg ih ih'
  case zeroEta u _ _ ih ih' => exact .zeroEta (F.value u) ih ih'
  case rewrite r hvw _ _ ih ih' => exact .rewrite (V.term C r) (V.conditional hvw) ih ih'
  case fixBeta _ _ ih ih' => exact .fixBeta ih ih'
  case fixNat _ _ ih ih' => exact .fixNat ih ih'
  case fixDiag _ _ ih ih' => exact .fixDiag ih ih'
  case fixUnique O _ _ _ _ _ ρ hρ hwf _ _ _ iht ihf ihu =>
    exact .fixUnique _ _ (InvImage.wf (V.ty O) hwf) iht ihf ihu
  case observeLaw e r hfun hR _ _ ih ih' =>
    have h := V.entails hR
    rw [V.star, V.assn_subst, V.top] at h
    exact .observeLaw _ _ (V.functional hfun) h ih ih'
  case exhaleWeaken e r hPP' hdet _ _ ih ih' =>
    exact .exhaleWeaken (F.value e) (V.term C r) (V.entails hPP') (V.determinate hdet) ih ih'
  case exhaleInhale r hsex _ _ ih ih' => exact .exhaleInhale (V.term C r) (V.singleton hsex) ih ih'
  case newDiscard r _ _ ih' ih => exact Location.newDiscard V.loc (V.term C r) ih ih'
  case inhaleInhale _ _ ih ih' => exact .inhaleInhale ih ih'
  case exhaleExhale hdP hdQ _ _ ih ih' => exact .exhaleExhale (V.determinate hdP) (V.determinate hdQ) ih ih'
  case newCommOp f v R r _ _ ih ih' => exact exchange V.loc (H.exchange f) ih ih'
  case newCommInhale _ _ ih ih' => exact Location.newCommInhale V.loc ih ih'
  case newCommExhale _ _ ih ih' => exact Location.newCommExhale V.loc ih ih'
  case newCommObserve _ _ ih ih' => exact Location.newCommObserve V.loc ih ih'
  case newCommNew _ _ ih ih' => exact Location.newCommNew V.loc ih ih'
  case ghostAssnInhale r hPP' _ ih =>
    exact .ghostAssnInhale (ε' := D.one) (V.term C r) (fun γ => hPP' ((V.env _).toFun γ)) ih
  case ghostAssnExhale r hPP' _ ih =>
    exact .ghostAssnExhale (ε' := D.one) (V.term C r) (fun γ => hPP' ((V.env _).toFun γ)) ih
  case ghostAssnObserve r hPP' _ ih =>
    exact .ghostAssnObserve (ε' := D.one) (V.term C r) (fun γ => hPP' ((V.env _).toFun γ)) ih
  case inhaleExhale r hav hprec _ _ ih' ih =>
    exact .inhaleExhale (V.term C r) (V.avail hav) (V.determinate hprec) ih ih'
  case newInhaleExhale r hav hprec _ _ ih' ih =>
    exact Location.newInhaleExhale V.loc (V.term C r) (V.availNu hav) (V.determinate hprec) ih ih'
  case newInhale r hsurj _ _ ih ih' => exact Location.newInhale V.loc (V.term C r) (V.name_surjective hsurj) ih ih'
  case havocIdem hprec _ _ ih ih' => exact .havocIdem (V.determinate hprec) ih ih'
  case havocAbsorb hQQ hprec _ _ ih ih' =>
    exact .havocAbsorb (V.entails hQQ) (V.determinate hprec) ih ih'
  case ax σ Z hax =>
    rcases H.ax hax σ with k | k
    · exact .ax (F.sub σ) (V.assn Z) k
    · exact .frameEq k (V.assn Z)
  case discard r _ hro _ _ ihc ih' ih => exact .discard (V.term C r) ihc ((G.pred _ _).2 hro) ih ih'
  case duplicate r _ hro _ _ ihc ih ih' => exact .duplicate (V.term C r) ihc ((G.pred _ _).2 hro) ih ih'
  case commuteRo r _ hro₁ _ hro₂ _ _ ih₁ ih₂ ih ih' =>
    exact .commuteRo (V.term C r) ih₁ ((G.pred _ _).2 hro₁) ih₂ ((G.pred _ _).2 hro₂) ih ih'
  case det _ hnb _ hdet _ ih ih' ihref => exact .det ih ((G.pred _ _).2 hnb) ih' ((G.pred _ _).2 hdet) ihref
  case replace r _ hnb hP hnc hsurj _ _ ihc ih ih' =>
    exact Location.replace V.loc (V.term C r) ihc ((G.pred _ _).2 hnb) (V.singleton hP)
      (V.noChoice hnc) (V.name_surjective hsurj) ih ih'
  case fixSim hside _ _ _ _ _ _ ih1 iht iht' ihh ih2 ihsim => exact .fixSim hside iht iht' ihh ih1 ih2 ihsim

end SSA.Ref.DataImplementation.Proofs
