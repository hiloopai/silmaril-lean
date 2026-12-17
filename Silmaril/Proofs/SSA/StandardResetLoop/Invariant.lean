module

public import Silmaril.Proofs.SSA.StandardResetLoop.Absorption
public import Silmaril.Proofs.SSA.StandardResetLoop.Effects
public import Silmaril.Proofs.SSA.StandardResetLoop.Commutations
public import Silmaril.Proofs.SSA.StandardResetLoop.Loops
public import Silmaril.Proofs.SSA.StandardResetLoop.Replacement

/-! All constructors of Neel Krishnaswami's Ref.Der. Adapted from
Ref/Sound and Silmaril's StandardReset for the two new observations. -/

@[expose] public noncomputable section
namespace SSA.StandardResetLoop.Proofs
open StandardReset
open Ref Nom SepAlg Machine
variable {Γ : Ctx sig} {k l : sig.LTy} {T : sig.Ty}

theorem AR.inhale {P : Assn I (T :: Γ)} {F : Assn I Γ}
    {r r' : RTm I (T :: Γ) l .reg} (hr : AR r r' (P.star F.wk)) :
    AR (.inhale T P r) (.inhale T P r') F := fun γ =>
  agree_step (P' := P.star F.wk) γ id (fun _ _ => rfl) (supports_inhale P γ)
    (triple_inhale (M₀ := I.mach) w1 (P.fam γ) (F.supports γ)) hr

set_option maxHeartbeats 3000000 in
theorem invariant {j} (d : Der sg E j) : Test j := by
  induction d with
  | stoup => exact fun _ x _ _ => Good.ret x _
  | fst _ h => exact fun γ x => h γ (.inl x)
  | snd _ h => exact fun γ x => h γ (.inr x)
  | pair _ _ h k =>
    rintro γ (x|x)
    · exact h γ x
    · exact k γ x
  | top => exact fun _ x => x.elim
  | lam _ h => exact fun γ x => h (γ,x)
  | fix _ d h k => exact good_fix h (nominal_sound d) k
  | @sletLab _ _ _ _ _ _ _ _ _ s _ d h k =>
    intro γ x π p
    exact good_slet γ h ((s.funSupports_den γ).apply x)
      (((nominal_sound d γ x).2 π p).2) (k γ x π p)
  | subLab _ e h => exact fun γ x π p => (h γ x π ((e.sound.2 x).has p)).mono (e.sound.1 γ x)
  | narrowLab _ _ h => exact h
  | meet _ _ h k =>
    intro γ x π p
    rw [LTyR.fx_meet,Fx.has_both] at p
    rw [LTyR.at_meet]
    exact fun a ha => ha.elim (h γ x π p.1 a) (k γ x π p.2 a)
  | exLab _ h => exact good_ex h
  | frameLab _ F h =>
    intro γ x π p
    rw [LTyR.fx_star] at p
    rw [LTyR.at_star]
    exact (h γ x π p).frame _
  | @eqEffectLab _ _ _ _ _ _ _ t t' _ _ d b _ e h =>
    exact fun γ x π p => good_of_eq (h γ x π p) (e γ x)
      ((t.funSupports_den γ).apply x) ((t'.funSupports_den γ).apply x)
      ((nominal_sound d).2.2 γ x) (fun a q g w j => ((nominal_sound b γ x).triple a q g w j).1)
  | thenLab _ _ h =>
    intro γ x π p
    rw [LTyR.fx_seq_apply,Fx.has_both] at p
    rw [LTyR.at_seq]
    exact h γ x π p.1
  | forgetLab _ h => exact h
  | @fixTotal _ _ _ _ _ _ K M _ _ ρ hρ _ _ d h k =>
    exact good_fix h (total_body (nominal_sound d))
      (good_ex (J' := .prod K.wk (M.lower ρ hρ)) k)
  | app _ v e h => exact fun γ π p => h γ (I.val v γ) π (e.has p)
  | @let_ _ _ _ _ _ _ v _ _ _ h =>
    exact fun γ π p a ha => h (γ,I.val v γ) π p a ⟨ha,rfl⟩
  | @letpair _ _ _ _ _ _ _ v _ _ _ h =>
    exact fun γ π p a ha => h ((γ,(I.val v γ).1),(I.val v γ).2) π p a ⟨ha,rfl⟩
  | op v e _ h => exact good_op v e (fun _ _ _ p => p.1) h
  | @opFresh _ _ _ _ f v e F _ _ hf _ h =>
    exact good_op (P := (((sg.sp f).postAt v e).star F.wk).and Assn.fresh)
      v e (fun _ _ _ p => ⟨p.1,p.2 hf⟩) h
  | @case _ _ _ _ _ _ _ v _ _ _ _ _ _ h k =>
    intro γ π p
    have pp := Fx.has_both.mp ((E.fx_join _ _).has p)
    simp only [RTm.den]
    cases eq : I.val v γ with
    | inl x => exact fun a ha => h (γ,x) π pp.1 a ⟨ha,eq⟩
    | inr x => exact fun a ha => k (γ,x) π pp.2 a ⟨ha,eq⟩
  | abort v => exact fun γ => (I.val v γ).elim
  | @sletReg _ _ _ _ _ _ _ _ r _ _ d h k =>
    exact fun γ π p => good_slet γ h (r.supports_den γ) (((nominal_sound d γ).2 π p).2) (k γ π p)
  | conseq _ e h => exact fun γ π p => (h γ π p).mono (e γ)
  | narrowReg _ _ h => exact h
  | or _ _ h k => exact fun γ π p a ha => ha.elim (h γ π p a) (k γ π p a)
  | exReg _ h =>
    rintro γ π p a ⟨x,hx⟩
    have e := h (γ,x) π p a hx
    rwa [RTm.den_wk] at e
  | bot => exact fun _ _ _ _ h => h.elim
  | frameReg _ F h => exact fun γ π p => (h γ π p).frame (F.sat γ)
  | inhale | par | inhaleTotal =>
    intro γ π p
    exact (Fx.not_has_none π (Fx.has_both.mp ((E.fx_seq _ _).has p)).1).elim
  | refillTotal | newInhaleTotal =>
    intro γ π p
    have hh := (Fx.has_both.mp ((E.fx_seq _ _).has p)).2
    exact (Fx.not_has_none π (Fx.has_both.mp ((E.fx_seq _ _).has hh)).1).elim
  | exhale e hd _ h => exact good_exhale e hd h
  | observe e hf _ h => exact good_observe e hf h
  | new _ h => exact good_new h
  | subEffectReg _ e h => exact fun γ π p => h γ π ((E.fx_le e).has p)
  | @eqEffectReg _ _ _ _ _ r r' _ _ _ d b _ e h =>
    exact fun γ π p => good_of_eq (h γ π p) (e γ) (r.supports_den γ) (r'.supports_den γ)
      ((nominal_sound d).2.2 γ) (fun a q g w j => ((nominal_sound b γ).triple a q g w j).1)
  | thenReg _ _ h => exact fun γ π p => h γ π (Fx.has_both.mp ((E.fx_seq _ _).has p)).1
  | roInv _ _ _ F _ h =>
    intro γ π p
    apply Good.frame _ (F.sat γ)
    exact (h γ π (Fx.has_both.mp ((E.fx_seq _ _).has p)).1).mono fun _ ha => ha.1
  | forgetReg _ h => exact h
  | reflReg => exact fun _ => same_refl _ _
  | symmReg _ h => exact fun γ => same_symm (h γ)
  | transReg _ _ h k => exact fun γ => same_trans (h γ) (k γ)
  | conseqEq _ e h => exact fun γ => Same.mono (h γ) (e γ)
  | narrowEq _ _ h => exact h
  | orEq _ _ h k => exact fun γ a p => p.elim (h γ a) (k γ a)
  | exEq _ h =>
    rintro γ a ⟨x,hx⟩
    have e := h (γ,x) a hx
    rwa [RTm.den_wk,RTm.den_wk] at e
  | botEq => exact fun _ _ h => h.elim
  | frameEq _ F h => exact fun γ => Same.frame (h γ) (F.sat γ)
  | effEq _ _ h => exact h
  | reflLab => exact fun _ _ => same_refl _ _
  | symmLab _ h => exact fun γ x => same_symm (h γ x)
  | transLab _ _ h k => exact fun γ x => same_trans (h γ x) (k γ x)
  | subEq _ e h => exact fun γ x => Same.mono (h γ x) (e.sound.1 γ x)
  | narrowEqLab _ _ h => exact h
  | frameEqLab _ F h =>
    intro γ x
    rw [LTyR.at_star]
    exact Same.frame (h γ x) _
  | effEqLab _ _ e h =>
    intro γ x
    rw [←LTyR.at_set _ Fx.none,←e,LTyR.at_set]
    exact h γ x
  | congFst _ h => exact fun γ x => h γ (.inl x)
  | congSnd _ h => exact fun γ x => h γ (.inr x)
  | congPair _ _ h k => exact AL.pair h k
  | congLam _ h => exact fun γ x => h (γ,x)
  | congFix _ d h k => exact AL.fix (validLab_none_iff.mp (nominal_sound d).1) h k
  | congSletLab _ d h k => exact AL.slet (validLab_none_iff.mp (nominal_sound d).1) h k
  | congSletReg _ d h k => exact AR.slet (nominal_sound d).1.typ h k
  | congApp _ e h => exact AR.app h e
  | congLet e _ h => exact AR.let_ e h
  | congLetpair e _ h => exact AR.letpair e h
  | congOp e hv _ h => exact AR.op e hv h
  | congCase e _ _ h k => exact AR.case e h k
  | congInhale _ h => exact AR.inhale h
  | congExhale e hd _ h => exact AR.exhale e hd h
  | congObserve e hf _ h => exact AR.observe e hf h
  | congNew _ h => exact AR.new h
  | andBeta1 => exact AL.of_eq (fun γ => RTm.den_fst_pair _ _ γ) _
  | andBeta2 => exact AL.of_eq (fun γ => RTm.den_snd_pair _ _ γ) _
  | andEta => exact AL.of_eq (fun γ => RTm.den_pair_eta _ γ) _
  | topEta => exact AL.of_eq (fun γ => RTm.den_top_eta _ _ γ) _
  | arrEta => exact AL.of_eq (fun γ => RTm.den_lam_eta _ γ) _
  | stoupBetaLab => exact AL.of_eq (fun γ => RTm.den_slet_beta _ _ γ) _
  | arrBeta => exact AR.of_eq (fun γ => RTm.den_app_lam _ _ γ) _
  | letBeta => exact AR.of_eq (fun γ => RTm.den_let_beta _ _ γ) _
  | prodBeta => exact AR.of_eq (fun γ => RTm.den_pair_beta _ _ _ γ) _
  | prodEta => exact AR.of_eq (fun γ => RTm.den_letpair_eta _ _ γ) _
  | sumBetaL => exact AR.of_eq (fun γ => RTm.den_case_inl _ _ _ γ) _
  | sumBetaR => exact AR.of_eq (fun γ => RTm.den_case_inr _ _ _ γ) _
  | sumEta => exact AR.of_eq (fun γ => RTm.den_case_eta _ _ γ) _
  | stoupBetaReg => exact AR.of_eq (fun γ => RTm.den_slet_beta _ _ γ) _
  | fixBeta => exact AL.of_eq (fun γ => RTm.den_fix_beta _ _ γ) _
  | fixNat => exact AL.of_eq (fun γ => RTm.den_fix_nat _ _ _ γ) _
  | fixDiag => exact AL.of_eq (fun γ => RTm.den_fix_diag _ _ γ) _
  | zeroEta u => exact AR.of_eq (fun γ => (I.val u γ).elim) _
  | rewrite r e =>
    intro γ a ha g w hj
    rw [RTm.den_subst₁,RTm.den_subst₁,e γ ⟨a,ha⟩]
    exact ⟨.rfl,fun _ _ _ _ => .rfl⟩
  | fixUnique ρ hρ wf d _ _ _ _ h => exact AL.unique ρ hρ wf (nominal_sound d).typ h
  | observeLaw e r hf h => exact AR.observeLaw e hf h r
  | exhaleWeaken e r h hd => exact AR.exhaleWeaken e h hd r
  | exhaleInhale r h => exact AR.exhaleInhale h r
  | newDiscard r => exact AR.newDiscard r _
  | inhaleInhale => exact AR.inhaleInhale
  | exhaleExhale p q => exact AR.exhaleExhale p q
  | newCommOp => exact AR.newCommOp
  | newCommInhale => exact AR.newCommInhale
  | newCommExhale => exact AR.newCommExhale
  | newCommObserve => exact AR.newCommObserve
  | newCommNew => exact AR.newCommNew
  | ghostAssnInhale _ h | ghostAssnExhale _ h | ghostAssnObserve _ h =>
    obtain rfl := Assn.ext h
    exact fun _ => same_refl _ _
  | inhaleExhale r a p => exact fun γ => cancel_available γ (a γ) p r _
  | newInhaleExhale r a p => exact AR.fresh_cancel a p r
  | newInhale r => exact AR.newInhale r _
  | havocIdem p d => exact AR.absorb (fun _ _ h => h) p (nominal_sound d)
  | havocAbsorb e p d => exact AR.absorb e p (nominal_sound d)
  | ax _ _ h => exact False.elim h
  | discard r d p _ _ h _ _ => exact AR.discard ⟨nominal_sound d,h⟩ p r
  | duplicate r d p _ _ h _ _ => exact AR.duplicate ⟨nominal_sound d,h⟩ p r
  | commuteRo r d p e q _ _ h k _ _ => exact AR.commuteRo ⟨nominal_sound d,h⟩ p ⟨nominal_sound e,k⟩ q r
  | det d p e q s h k _ => exact AR.det ⟨nominal_sound d,h⟩ p ⟨nominal_sound e,k⟩ q (nominal_sound s).2.2
  | @replace _ _ J _ _ _ _ _ _ _ _ r d p a b _ _ _ h _ _ =>
    exact replacement (J := J) r d h p a b
  | @fixSim _ _ J _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ side d e f _ _ _ h k u _ _ s =>
    exact simulation (J := J) d e f h k u side s

end SSA.StandardResetLoop.Proofs
