module

public import Silmaril.SSA.ImplementationMaps.Rules.Defs
import Silmaril.Proofs.SSA.ImplementationMaps.Rules.Logic

/-! Simultaneous transport of the typing and equation rules of Krishnaswami's §7.1. -/

public section

namespace SSA.Ref.ImplementationMaps.Proofs

open Nom

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {Γ : Ctx S} {l : S.LTy} {A : S.Ty} {F : Syntax I}
  {E D : EffAlg I} {G : Effects F E D} {U V : Specs I}

theorem splice {m : Mode} {L : LTyR I Γ l} {c : RTm I Γ (.arr A) .reg}
    {r : RTm I (A :: Γ) l .reg} {P Z : Assn I Γ} {Q : Assn I (A :: Γ)} {a b : D.E Γ}
    (hc : Der V D (.reg .tot (.arr A Q Fx.one) c P a))
    (hr : Der V D (.reg m L.wk r (Q.star Z.wk) (D.wk b))) :
    Der V D (.reg m L (.slet (.lam r) c) (P.star Z) (D.seq a b)) := by
  have hm : Der V D (.reg m (.arr A Q Fx.one) c P a) := by
    cases m with
    | tot => exact hc
    | part => exact .forgetReg hc
  refine .sletReg ?_ (.thenReg (.frameReg hm Z) b)
  exact .subLab (.lam hr) (.arr (fun _ _ h => h)
    ((D.fx_wk b).trans (Fx.both_le_right Fx.one (D.fx b))))

theorem typed_call (H : Actions G U V) {m : Mode} {L : LTyR I Γ l} {f : S.EOp}
    (v : Tm S .pure Γ (S.esrc f)) (e : Tm S .pure Γ (U.sp f).G)
    {r : RTm I (S.etrg f :: Γ) l .reg} {Z : Assn I Γ} {a : D.E Γ}
    (hr : Der V D (.reg m L.wk r ((F.assn ((U.sp f).postAt v e)).star Z.wk) (D.wk a))) :
    Der V D (.reg m L (call (F.body f) (F.value v) r)
      ((F.assn ((U.sp f).preAt v e)).star Z) (D.seq (G.send (E.act f v)) a)) := by
  cases hb : F.body f with
  | none =>
    obtain ⟨e', hp, hq, ha⟩ := H.kept hb v e
    rw [hp, ha]
    rw [hq] at hr
    exact .op _ e' hr
  | some t => exact splice (H.typed hb v e) hr

private theorem inst_subst {f : S.EOp} (t : Body I f) (v : Tm S .pure Γ (S.esrc f)) :
    (t.subst (argument (.var .z))).subst₁ v = t.subst (argument v) := by
  rw [RTm.subst₁, subst_comp, argument_comp]
  simp [Tm.subst, Subst.cons]

theorem congr_call (H : Actions G U V) (K : Logic F) {L : LTyR I Γ l} {f : S.EOp}
    {v w : Tm S .pure Γ (S.esrc f)} (e : Tm S .pure Γ (U.sp f).G)
    {r s : RTm I (S.etrg f :: Γ) l .reg} {Z : Assn I Γ}
    (hv : I.ValEq v w)
    (hr : Der V D (.eqReg L.wk r s ((F.assn ((U.sp f).postAt v e)).star Z.wk))) :
    Der V D (.eqReg L (call (F.body f) (F.value v) r) (call (F.body f) (F.value w) s)
      ((F.assn ((U.sp f).preAt v e)).star Z)) := by
  cases hb : F.body f with
  | none =>
    obtain ⟨e', hp, hq, _⟩ := H.kept hb v e
    rw [hp]
    rw [hq] at hr
    exact .congOp e' (valEq K hv) hr
  | some t =>
    have hp : (U.sp f).preAt w e = (U.sp f).preAt v e :=
      assn_ext fun γ => by simp only [Spec.preAt, hv γ]
    have hq : (U.sp f).postAt w e = (U.sp f).postAt v e :=
      assn_ext fun γ => by simp only [Spec.postAt, hv γ.1]
    have a := (H.typed hb v e).forgetReg
    have b := (H.typed hb w e).forgetReg
    rw [hp, hq] at b
    rw [← inst_subst t (F.value v)] at a
    rw [← inst_subst t (F.value w)] at b
    have eq := Der.rewrite _ (fun γ _ => valEq K hv γ) a b
    simp only [inst_subst] at eq
    exact .congSletReg (.congLam hr) (.frameEq eq Z)

set_option maxHeartbeats 4000000 in
/-- Transport both modes and both sorts of equations in one induction. -/
theorem preserve (H : Rules G U V) {j : Judg I E} (d : Der U E j) : Der V D (G.judgement j) := by
  have K := H.logic
  induction d <;>
    simp only [Effects.judgement, RTm.choice, RTm.havoc, Syntax.term, Syntax.label,
      RTm.wk, RTm.subst₁, RTm.subst₂, RTm.substTop, term_ren, term_subst, term_ssubst,
      sub_id, sub_wk, sub_cons, sub_pair K, F.value_var, F.value_ren, K.pair, K.inl, K.inr,
      K.and, K.or, K.emp, K.star, K.ex, F.assn_ren, assn_wk K, assn_subst K, assn_bot K,
      eqTop K, pairTop K, inlTop K, inrTop K, fresh K, fresh₂ K,
      label_wk K, label_ex K, label_star K, label_and K, label_meet K, label_lower K,
      label_seq, label_set, label_subst K, G.one, F.assn_subst, G.wk, G.seq, G.join, G.new, G.inhale, G.exhale,
      G.observe, G.par, ← fx G] at *
  case stoup => exact .stoup
  case fst _ ih => exact .fst ih
  case snd _ ih => exact .snd ih
  case pair _ _ ih ih' => exact .pair ih ih'
  case top => exact .top
  case lam _ ih => exact .lam ih
  case fix _ _ ih ih' => exact .fix ih ih'
  case sletLab _ _ ih ih' => exact .sletLab ih ih'
  case subLab _ hM ih => exact .subLab ih (subtype K hM)
  case narrowLab _ hL ih => exact .narrowLab ih (subtype K hL)
  case meet _ _ ih ih' => exact .meet ih ih'
  case exLab _ ih => exact .exLab ih
  case frameLab _ Z ih => exact .frameLab ih (F.assn Z)
  case eqEffectLab _ hM _ _ ih ihe ih' => exact .eqEffectLab ih (label_mask (F := F) hM) ihe ih'
  case thenLab _ φ ih => exact .thenLab ih φ
  case forgetLab _ ih => exact .forgetLab ih
  case fixTotal ρ hρ hwf _ _ ih ih' => exact .fixTotal ρ hρ hwf ih ih'
  case app _ v ih hφ => exact .app ih (F.value v) hφ
  case let_ _ ih => exact .let_ ih
  case letpair _ ih => exact .letpair ih
  case op v e _ _ ε _ ih => exact typed_call H.toActions v e ih
  case opFresh v e _ _ ε hf _ ih =>
    obtain ⟨hb, hf'⟩ := H.fresh hf
    obtain ⟨e', hp, hq, ha⟩ := H.kept hb v e
    rw [hb, hp, ha]
    rw [hq] at ih
    exact .opFresh _ e' hf' ih
  case case _ _ ih ih' => exact .case ih ih'
  case abort v => exact .abort (F.value v)
  case sletReg _ _ ih ih' => exact .sletReg ih ih'
  case conseq _ hP ih => exact .conseq ih (entails K hP)
  case narrowReg _ hL ih => exact .narrowReg ih (subtype K hL)
  case or _ _ ih ih' => exact .or ih ih'
  case exReg _ ih => exact .exReg ih
  case bot => exact .bot
  case frameReg _ Z ih => exact .frameReg ih (F.assn Z)
  case inhale _ ih => exact .inhale ih
  case exhale e hdet _ ih => exact .exhale (F.value e) (K.determinate hdet) ih
  case observe e hfun _ ih => exact .observe (F.value e) (K.functional hfun) ih
  case new _ ih => exact .new ih
  case par _ _ t₁ t₂ _ ih₁ ih₂ ih => exact .par ih₁ ih₂ (H.thread t₁) (H.thread t₂) ih
  case subEffectReg _ hle ih => exact .subEffectReg ih (G.le hle)
  case eqEffectReg _ _ _ ih ihe ih' => exact .eqEffectReg ih ihe ih'
  case thenReg _ δ ih => exact .thenReg ih (G.send δ)
  case roInv _ hro Z' Z δ ih => exact .roInv ih ((G.pred _ _).2 hro) (F.assn Z') (F.assn Z) (G.send δ)
  case forgetReg _ ih => exact .forgetReg ih
  case inhaleTotal hav _ ih => exact .inhaleTotal (K.avail hav) ih
  case refillTotal e hdet hroom _ ih => exact .refillTotal (F.value e) (K.determinate hdet) (K.room hroom) ih
  case newInhaleTotal hav _ ih => exact .newInhaleTotal (K.availNu hav) ih
  case reflReg _ ih => exact .reflReg ih
  case symmReg _ ih => exact .symmReg ih
  case transReg _ _ ih ih' => exact .transReg ih ih'
  case conseqEq _ hP ih => exact .conseqEq ih (entails K hP)
  case narrowEq _ hL ih => exact .narrowEq ih (subtype K hL)
  case orEq _ _ ih ih' => exact .orEq ih ih'
  case exEq _ ih => exact .exEq ih
  case botEq r r' => exact .botEq (F.term r) (F.term r')
  case frameEq _ Z ih => exact .frameEq ih (F.assn Z)
  case effEq _ hL ih => exact .effEq ih (label_mask (F := F) hL)
  case reflLab _ ih => exact .reflLab ih
  case symmLab _ ih => exact .symmLab ih
  case transLab _ _ ih ih' => exact .transLab ih ih'
  case subEq _ hM ih => exact .subEq ih (subtype K hM)
  case narrowEqLab _ hL ih => exact .narrowEqLab ih (subtype K hL)
  case frameEqLab _ Z ih => exact .frameEqLab ih (F.assn Z)
  case effEqLab _ hL hM ih => exact .effEqLab ih (label_mask (F := F) hL) (label_mask (F := F) hM)
  case congFst _ ih => exact .congFst ih
  case congSnd _ ih => exact .congSnd ih
  case congPair _ _ ih ih' => exact .congPair ih ih'
  case congLam _ ih => exact .congLam ih
  case congFix _ _ ih ih' => exact .congFix ih ih'
  case congSletLab _ _ ih ih' => exact .congSletLab ih ih'
  case congApp _ hv ih => exact .congApp ih (valEq K hv)
  case congLet hv _ ih => exact .congLet (valEq K hv) ih
  case congLetpair hv _ ih => exact .congLetpair (valEq K hv) ih
  case congOp e Z _ _ hv _ ih => exact congr_call H.toActions K e hv ih
  case congCase hv _ _ ih ih' => exact .congCase (valEq K hv) ih ih'
  case congSletReg _ _ ih ih' => exact .congSletReg ih ih'
  case congInhale _ ih => exact .congInhale ih
  case congExhale e hdet _ ih => exact .congExhale (F.value e) (K.determinate hdet) ih
  case congObserve e hfun _ ih => exact .congObserve (F.value e) (K.functional hfun) ih
  case congNew _ ih => exact .congNew ih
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
  case rewrite r hvw _ _ ih ih' => exact .rewrite (F.term r) (conditional K hvw) ih ih'
  case fixBeta _ _ ih ih' => exact .fixBeta ih ih'
  case fixNat _ _ ih ih' => exact .fixNat ih ih'
  case fixDiag _ _ ih ih' => exact .fixDiag ih ih'
  case fixUnique ρ hρ hwf _ _ _ iht ihf ihu => exact .fixUnique ρ hρ hwf iht ihf ihu
  case observeLaw e r hfun hR _ _ ih ih' =>
    have h := entails K hR
    rw [K.star, assn_subst K, assn_top K] at h
    exact .observeLaw _ _ (K.functional hfun) h ih ih'
  case exhaleWeaken e r hPP' hdet _ _ ih ih' =>
    exact .exhaleWeaken (F.value e) (F.term r) (entails K hPP') (K.determinate hdet) ih ih'
  case exhaleInhale r hsex _ _ ih ih' => exact .exhaleInhale (F.term r) (K.singleton hsex) ih ih'
  case newDiscard r _ _ ih' ih => exact .newDiscard (F.term r) ih ih'
  case inhaleInhale _ _ ih ih' => exact .inhaleInhale ih ih'
  case exhaleExhale hdP hdQ _ _ ih ih' => exact .exhaleExhale (K.determinate hdP) (K.determinate hdQ) ih ih'
  case newCommOp f v R r _ _ ih ih' =>
    cases hb : F.body f with
    | none => rw [hb] at ih ih'; exact .newCommOp ih ih'
    | some t => rw [hb] at ih ih'; exact H.newComm hb _ _ ih ih'
  case newCommInhale _ _ ih ih' => exact .newCommInhale ih ih'
  case newCommExhale _ _ ih ih' => exact .newCommExhale ih ih'
  case newCommObserve _ _ ih ih' => exact .newCommObserve ih ih'
  case newCommNew _ _ ih ih' => exact .newCommNew ih ih'
  case ghostAssnInhale r hPP' _ ih =>
    exact .ghostAssnInhale (ε' := D.one) (F.term r) (fun γ => congrArg (fun P => (F.assn P).sat γ) (assn_ext hPP')) ih
  case ghostAssnExhale r hPP' _ ih =>
    exact .ghostAssnExhale (ε' := D.one) (F.term r) (fun γ => congrArg (fun P => (F.assn P).sat γ) (assn_ext hPP')) ih
  case ghostAssnObserve r hPP' _ ih =>
    exact .ghostAssnObserve (ε' := D.one) (F.term r) (fun γ => congrArg (fun P => (F.assn P).sat γ) (assn_ext hPP')) ih
  case inhaleExhale r hav hprec _ _ ih' ih =>
    exact .inhaleExhale (F.term r) (K.avail hav) (by rw [← assn_wk K]; exact K.determinate hprec) ih ih'
  case newInhaleExhale r hav hprec _ _ ih' ih =>
    exact .newInhaleExhale (F.term r) (K.availNu hav) (by rw [← assn_wk K]; exact K.determinate hprec) ih ih'
  case newInhale r hsurj _ _ ih ih' => exact .newInhale (F.term r) hsurj ih ih'
  case havocIdem hprec _ _ ih ih' => exact .havocIdem (by rw [← assn_wk K]; exact K.determinate hprec) ih ih'
  case havocAbsorb hQQ hprec _ _ ih ih' =>
    exact .havocAbsorb (entails K hQQ) (by rw [← assn_wk K]; exact K.determinate hprec) ih ih'
  case ax σ Z hax =>
    rcases H.ax hax σ with k | k
    · exact .ax (F.sub σ) (F.assn Z) k
    · exact .frameEq k (F.assn Z)
  case discard r _ hro _ _ ihc ih' ih => exact .discard (F.term r) ihc ((G.pred _ _).2 hro) ih ih'
  case duplicate r _ hro _ _ ihc ih ih' => exact .duplicate (F.term r) ihc ((G.pred _ _).2 hro) ih ih'
  case commuteRo r _ hro₁ _ hro₂ _ _ ih₁ ih₂ ih ih' =>
    exact .commuteRo (F.term r) ih₁ ((G.pred _ _).2 hro₁) ih₂ ((G.pred _ _).2 hro₂) ih ih'
  case det _ hnb _ hdet _ ih ih' ihref => exact .det ih ((G.pred _ _).2 hnb) ih' ((G.pred _ _).2 hdet) ihref
  case replace r _ hnb hP hnc hsurj _ _ ihc ih ih' =>
    exact .replace (F.term r) ihc ((G.pred _ _).2 hnb) (K.singleton hP) (K.noChoice hnc) hsurj ih ih'
  case fixSim hside _ _ _ _ _ _ ih1 iht iht' ihh ih2 ihsim => exact .fixSim hside iht iht' ihh ih1 ih2 ihsim

end SSA.Ref.ImplementationMaps.Proofs
