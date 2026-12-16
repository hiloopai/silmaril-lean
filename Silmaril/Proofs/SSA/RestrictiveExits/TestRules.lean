module

public import Silmaril.Proofs.SSA.RestrictiveExits.InnerLaws
public import Silmaril.SSA.DeterministicRule.Defs

/-! Joint induction over the actual pinned typing and equality rules. -/

@[expose] public section
namespace SSA.RestrictiveTest

open Ref Nom SepAlg Answer
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {Γ : Ctx S} {l k m : S.LTy} {p : S.CTy}
  {Sg : Specs I} {𝓔 : CEffAlg T} {Ax : CAx T}
  {o : Oracle I}

private theorem eqTop {A : S.Ty} (v : Tm S .pure Γ A) (γ : I.env Γ) w :
    w ∈ (Assn.eqTop (I := T.parts) v).sat (γ,I.val v γ) := (T.val_eq v γ).symm

private theorem pairTop {A B : S.Ty} (v : Tm S .pure Γ (.prod A B)) (γ : I.env Γ) w :
    w ∈ (Assn.pairTop (I := T.parts) v).sat ((γ,(I.val v γ).1),(I.val v γ).2) := T.val_eq v γ

private theorem substEq {A : S.Ty} {P : CAssn T (A :: Γ)} {v : Tm S .pure Γ A}
    {γ : I.env Γ} {w} (h : w ∈ (P.subst v).sat γ) : w ∈ P.sat (γ,I.val v γ) := by
  rw [← T.val_eq]
  exact h

private theorem prefixGrade {A : S.Ty} {ε δ : 𝓔.E Γ} :
    𝓔.pred .ro (𝓔.seq δ ε) → 𝓔.pred .ro (𝓔.wk (A := A) ε) :=
  fun h => 𝓔.pred_wk _ _ (𝓔.pred_seq _ _ _ h).2

structure Admissible (o : Oracle I) (Sg : Specs I) : Prop where
  main : ∀ f a g q, q ∈ (Sg.sp f).pre a g → q ∈ (Sg.sp f).post a g (o.main f)
  alt : ∀ f a g q, q ∈ (Sg.sp f).pre a g → q ∈ (Sg.sp f).post a g (o.alt f)
  lose : ∀ f a g q, q ∈ (Sg.sp f).pre a g → o.enabled f = true →
    q ≠ emp ∧ emp ∈ (Sg.sp f).post a g (o.main f)

variable [Peak 𝔸 W] [Subsingleton (I.base I.loc)]

theorem test_step (post : Admissible o Sg)
    (fresh : ∀ f, ¬ Sg.fresh f)
    (noAx : ∀ {Γ l} (L : LTyR T.parts Γ l) r s P, ¬ Ax L r s P)
    {j : CJudg T 𝓔} {c : CRule} (d : CStep Sg 𝓔 Ax (Holds o) c j) : Holds o j := by
  cases d with
  | stoup => exact fun _ _ _ h => ⟨h, fun _ => rfl, id⟩
  | fst _ ih => exact fun γ w a => ih γ w (.inl a)
  | snd _ ih => exact fun γ w a => ih γ w (.inr a)
  | pair _ ih ik => exact fun γ w a => by cases a <;> first | apply ih | apply ik
  | top => exact fun _ _ a => a.elim
  | lam _ ih => exact fun γ w a ha => (ih (γ,a) w ha).drop
  | fix ih ik => exact fixed ih ik
  | fixTotal _ _ wf ih ik => exact fixed_total wf ih ik
  | sletLab _ ih ik => exact fun γ w a ha => Good.then (ik γ w a ha) (ih γ w)
  | sletReg _ ih ik => exact fun γ w ha => Good.then (ik γ w ha) (ih γ w)
  | forgetLab ih => exact fun γ w a ha => Good.mono (ih γ w a ha) False.elim id (fun _ => id) (fun _ _ => id)
  | forgetReg ih => exact fun γ w ha => Good.mono (ih γ w ha) False.elim id (fun _ => id) (fun _ _ => id)
  | subLab _ ih h => exact fun γ w a ha => (ih γ w a (h.sound.1 γ a ha)).down (h.sound.2 a).1
  | narrowLab _ ih h => exact fun γ w a ha => (ih γ w a ha).narrow h
  | narrowReg _ ih h => exact fun γ w ha => (ih γ w ha).narrow h
  | meet _ ih ik =>
    intro γ w a ha
    rw [LTyR.at_meet] at ha
    rw [read, LTyR.fx_meet]
    exact ha.elim (fun h => (ih γ w a h).down And.left) (fun h => (ik γ w a h).down And.right)
  | frameLab _ ih _ =>
    intro γ w a ha
    rw [LTyR.at_star] at ha
    obtain ⟨u,v,hu,hv,hj⟩ := ha
    rw [read, LTyR.fx_star]
    exact (ih γ u a hu).frame hv hj
  | frameReg _ ih _ =>
    rintro γ w ⟨u,v,hu,hv,hj⟩
    exact (ih γ u hu).frame hv hj
  | exLab _ ih =>
    intro γ w a ha
    rw [LTyR.at_ex] at ha
    obtain ⟨x,hx⟩ := ha
    rw [read, LTyR.fx_ex, ← test_wk o _ γ x]
    exact (ih (γ,x) w a hx).drop
  | exReg _ ih =>
    rintro γ w ⟨a,ha⟩
    rw [← test_wk o _ γ a]
    exact (ih (γ,a) w ha).drop.down (𝓔.pred_wk _ _)
  | app _ ih v h => exact fun γ w ha => (ih γ w (I.val v γ) (substEq ha)).down h.1
  | @let_ _ _ _ _ _ _ v _ _ ih =>
    exact fun γ w ha => (ih (γ,I.val v γ) w ⟨ha,eqTop (T := T) v γ w⟩).drop.down (𝓔.pred_wk _ _)
  | @letpair _ _ _ _ _ _ _ v _ _ ih =>
    exact fun γ w ha => (ih ((γ,(I.val v γ).1),(I.val v γ).2) w ⟨ha,pairTop (T := T) v γ w⟩).drop.drop.down
      (fun u => 𝓔.pred_wk _ _ (𝓔.pred_wk _ _ u))
  | @case _ _ _ _ _ _ _ v _ _ _ _ ih ik =>
    intro γ w ha
    simp only [test]
    cases e : I.val v γ with
    | inl a =>
      exact (ih (γ,a) w ⟨ha, (T.val_eq v γ).trans e⟩).drop.down
        (fun u => 𝓔.pred_wk _ _ (𝓔.pred_join _ _ _ u).1)
    | inr a =>
      exact (ik (γ,a) w ⟨ha, (T.val_eq v γ).trans e⟩).drop.down
        (fun u => 𝓔.pred_wk _ _ (𝓔.pred_join _ _ _ u).2)
  | abort _ v => exact fun γ => (I.val v γ).elim
  | conseq _ ih h => exact fun γ w ha => ih γ w (h γ ha)
  | or _ ih ik => exact fun γ w ha => ha.elim (ih γ w) (ik γ w)
  | bot => exact fun _ _ h => h.elim
  | @op μ Γ l L f v e F r ε ih =>
    rintro γ w ⟨q, d, hq, hd, hj⟩
    have hv := (ih (γ, o.main f) w ⟨q, d, ⟨post.main f _ _ _ hq.1, hq.2⟩, hd, hj⟩).drop
    refine Good.add (hv.down prefixGrade) _ ?_
    intro tot
    have alt := ih (γ, o.alt f) w ⟨q, d, ⟨post.alt f _ _ _ hq.1, hq.2⟩, hd, hj⟩
    cases hb : stuck o r (γ, o.alt f) () with
    | false => simp
    | true =>
      rw [stuck_loop o _ _ _ hb] at alt
      exact (alt tot).elim
  | opFresh _ _ _ h | congOpFresh _ _ h => exact (fresh _ h).elim
  | @inhale _ _ _ _ P _ _ _ ih | @inhaleTotal _ _ _ _ P _ _ _ _ ih =>
    intro γ w ha
    simp only [test]
    by_cases h : ∃ a, emp ∈ P.sat (γ,a)
    · obtain ⟨a, hp, e⟩ := select_some h mark
      rw [e, ret_then]
      exact (ih (γ,a) w (lift_at hp ha)).drop.down prefixGrade
    · rw [select_none h]
      exact fun u => 𝓔.not_inhale .ro (𝓔.pred_seq _ _ _ u).1
  | exhale _ v h ih =>
    intro γ w ha
    obtain ⟨q, hq, hf⟩ := lifted ha
    simp only [test]
    by_cases k : q = emp
    · subst q
      rw [remove_emp (a := I.val v γ) hq (h γ), ret_then]
      exact (ih (γ,I.val v γ) w ⟨hf rfl, eqTop (T := T) v γ w⟩).drop.down prefixGrade
    · rw [remove_nonempty (a := I.val v γ) hq k (h γ)]
      exact fun u => 𝓔.not_ro_exhale (𝓔.pred_seq _ _ _ u).1
  | observe _ v h ih =>
    intro γ w ha
    obtain ⟨q, hq, _⟩ := lifted ha
    simp only [test]
    rw [witness_fun (a := I.val v γ) hq (h γ), ret_then]
    exact (ih (γ,I.val v γ) w ⟨ha, eqTop (T := T) v γ w⟩).drop.down prefixGrade
  | new _ ih =>
    exact fun γ w ha => (ih (γ,_) w ⟨ha, new_fresh _⟩).drop.down prefixGrade
  | fork | forkTotal => exact fun _ _ _ u => 𝓔.pred_fork .ro (𝓔.pred_seq _ _ _ u).1
  | join | joinTotal => exact fun _ _ _ u => 𝓔.not_joinT .ro _ (𝓔.pred_seq _ _ _ u).1
  | detach => exact fun _ _ _ u => 𝓔.pred_detach .ro _ (𝓔.pred_seq _ _ _ u).1
  | newlock => exact fun _ _ _ u => 𝓔.pred_newlock .ro (𝓔.pred_seq _ _ _ u).1
  | acquire => exact fun _ _ _ u => 𝓔.not_acquire .ro _ (𝓔.pred_seq _ _ _ u).1
  | acquire1 => exact fun _ _ _ u => 𝓔.not_acquire1 .ro _ (𝓔.pred_seq _ _ _ u).1
  | release => exact fun _ _ _ u => 𝓔.pred_release .ro _ (𝓔.pred_seq _ _ _ u).1
  | destroy => exact fun _ _ _ u => 𝓔.pred_destroy .ro _ (𝓔.pred_seq _ _ _ u).1
  | subEffectReg _ ih h => exact fun γ w ha => (ih γ w ha).down (𝓔.pred_le _ _ _ _ h)
  | thenReg _ ih δ => exact fun γ w ha => ((ih γ w ha).seq _).down (𝓔.pred_seq _ _ _)
  | thenLab _ ih δ =>
    intro γ w a ha
    rw [LTyR.at_seq] at ha
    rw [read, LTyR.fx_seq_apply]
    exact (ih γ w a ha).seq _
  | @roInv _ _ _ L _ _ _ ih _ F _ _ =>
    rintro γ w ⟨u,v,⟨ha,hf⟩,hv,hj⟩
    have val := ih γ u ha
    have val' : Valid (L.and F) γ u _ _ _ :=
      Good.mono val id id (fun _ hx => by rw [adm, LTyR.at_and]; exact ⟨hx, hf⟩)
        (fun _ _ hx => by rwa [read, LTyR.fx_and])
    exact ((val'.frame hv hj).seq _).down (𝓔.pred_seq _ _ _)
  | eqEffectReg _ ih he ik =>
    intro γ w ha
    have v := ik γ w ha
    exact (he (.inl rfl) γ w ha).2.transfer (ih γ w ha) v
  | eqEffectLab _ ih h he ik =>
    intro γ w a ha
    have v := ik γ w a ha
    exact (he (.inl rfl) γ w a ha).2.transfer (ih γ w a (by rwa [LTyR.at_eq_of_set_eq h])) v
  | reflReg ih => exact fun _ γ w ha => (ih γ w ha).equal rfl
  | reflLab ih => exact fun _ γ w a ha => (ih γ w a ha).equal rfl
  | symmReg ih =>
    intro b γ w ha
    obtain ⟨h,e⟩ := ih b γ w ha
    exact ⟨e.safe h, e.symm⟩
  | symmLab ih =>
    intro b γ w a ha
    obtain ⟨h,e⟩ := ih b γ w a ha
    exact ⟨e.safe h, e.symm⟩
  | transReg ih ik =>
    intro b γ w ha
    exact ⟨(ih b γ w ha).1, (ih b γ w ha).2.trans (ik b γ w ha).2⟩
  | transLab ih ik =>
    intro b γ w a ha
    exact ⟨(ih b γ w a ha).1, (ih b γ w a ha).2.trans (ik b γ w a ha).2⟩
  | eqConseq ih h => exact fun b γ w ha => ih b γ w (h γ ha)
  | eqNarrowReg ih h => exact fun b γ w ha => (ih b γ w ha).map (h.sound.1 γ)
  | eqOr ih ik => exact fun b γ w ha => ha.elim (ih b γ w) (ik b γ w)
  | eqEx ih =>
    rintro b γ w ⟨a,ha⟩
    have h := (ih b (γ,a) w ha).drop
    rw [test_wk, test_wk] at h
    exact h
  | eqBot => exact fun _ _ _ h => h.elim
  | eqFrameReg ih _ =>
    rintro b γ w ⟨u,v,hu,hv,hj⟩
    exact (ih b γ u hu).frame hv hj
  | effReg ih e =>
    exact fun b γ w ha => (ih b γ w ha).map fun _ => by rw [LTyR.at_eq_of_set_eq e]
  | eqSubLab ih h => exact fun b γ w a ha => ih b γ w a (h.sound.1 γ a ha)
  | eqNarrowLab ih h => exact fun b γ w a ha => (ih b γ w a ha).map (h.sound.1 γ)
  | eqFrameLab ih _ =>
    intro b γ w a ha
    rw [LTyR.at_star] at ha
    obtain ⟨u,v,hu,hv,hj⟩ := ha
    exact (ih b γ u a hu).frame hv hj
  | effLab ih e h =>
    intro b γ w a ha
    rw [← LTyR.at_eq_of_set_eq h] at ha
    exact (ih b γ w a ha).map fun _ => by rw [LTyR.at_eq_of_set_eq e]
  | congFst ih => exact fun b γ w a => ih b γ w (.inl a)
  | congSnd ih => exact fun b γ w a => ih b γ w (.inr a)
  | congPair ih ik =>
    intro b γ w a
    cases a <;> first | apply ih b | apply ik b
  | congLam _ ih => exact fun b γ w a ha => (ih b (γ,a) w ha).drop
  | congFix ih ik => exact fixed_eq ih ik
  | congSletLab ih ik => exact fun b γ w a ha => (ik b γ w a ha).bind (ih b γ)
  | congSletReg ih ik => exact fun b γ w ha => (ik b γ w ha).bind (ih b γ)
  | congApp ih v => exact fun b γ w ha => ih b γ w (I.val v γ) (substEq ha)
  | @congLet _ _ _ _ _ _ v _ _ ih =>
    exact fun b γ w ha => (ih b (γ,I.val v γ) w ⟨ha,eqTop (T := T) v γ w⟩).drop
  | @congLetpair _ _ _ _ _ _ _ v _ _ ih =>
    exact fun b γ w ha => (ih b ((γ,(I.val v γ).1),(I.val v γ).2) w
      ⟨ha,pairTop (T := T) v γ w⟩).drop.drop
  | @congCase _ _ _ _ _ _ _ v _ _ _ _ ih ik =>
    intro b γ w ha
    simp only [test]
    cases e : I.val v γ with
    | inl a => exact (ih b (γ,a) w ⟨ha, (T.val_eq v γ).trans e⟩).drop
    | inr a => exact (ik b (γ,a) w ⟨ha, (T.val_eq v γ).trans e⟩).drop
  | @congOp _ Γ l L f v e F r s ih =>
    rintro b γ w ⟨q, d, hq, hd, hj⟩
    have h := (ih b (γ, o.main f) w ⟨q, d, ⟨post.main f _ _ _ hq.1, hq.2⟩, hd, hj⟩).drop
    let left := o.enabled f && stuck o r (γ, o.alt f) ()
    let right := o.enabled f && stuck o s (γ, o.alt f) ()
    refine Match.trans (bits left right h.1 ?_) (Match.add h right)
    intro diff
    have tag : o.enabled f = true := by
      cases hh : o.enabled f
      · exact (diff (by simp [left, right, hh])).elim
      · rfl
    obtain ⟨hne, hz⟩ := post.lose f _ _ _ hq.1 tag
    exact ⟨d, ⟨q, hne, hj⟩, (ih b (γ, o.main f) d (lift_at hz hd)).drop.1⟩
  | andBeta1 _ ih | andBeta2 _ ih => exact fun _ γ w a ha => (ih γ w a ha).equal rfl
  | andEta ih _ =>
    exact fun _ γ w a ha => (ih γ w a ha).equal (by cases a <;> rfl)
  | topEta => exact fun _ _ _ a => a.elim
  | arrEta ih _ =>
    exact fun _ γ w a ha => (ih γ w a ha).equal (by simp only [test, Model.val]; rw [test_wk]; rfl)
  | stoupBetaLab ih _ =>
    exact fun _ γ w a ha => (ih γ w a ha).equal (by rw [test_ssubst]; rfl)
  | stoupBetaReg ih _ =>
    exact fun _ γ w ha => (ih γ w ha).equal (by rw [test_ssubst]; rfl)
  | arrBeta ih _ | letBeta ih _ | sumBetaL ih _ | sumBetaR ih _ =>
    exact fun _ γ w ha => (ih γ w ha).equal (by rw [test_one]; first | rfl | simp [test, Model.val])
  | prodBeta ih _ =>
    intro _ γ w ha
    refine (ih γ w ha).equal ?_
    rw [CTm.subst₂, test_subst, I.substEnv_cons, I.substEnv_cons, I.substEnv_id]
    simp [test, Model.val]
  | prodEta ih _ =>
    intro _ γ w ha
    refine (ih γ w ha).equal ?_
    simp only [test, test_subst]
    rw [Subst.pair, I.substEnv_cons, I.substEnv_wk₂]
    simp [Model.val, Model.substEnv_cons, Model.substEnv_id]
    rfl
  | @sumEta _ _ _ _ _ _ _ _ _ v _ ih _ =>
    intro _ γ w ha
    refine (ih γ w ha).equal ?_
    simp only [test, test_one]
    cases I.val v γ <;> simp only [Sum.elim_inl, Sum.elim_inr] <;>
      rw [CTm.substTop, test_subst, I.substEnv_cons, I.substEnv_wk] <;> simp [Model.val] <;> rfl
  | zeroEta v => exact fun _ γ => (I.val v γ).elim
  | rewrite _ h ih _ =>
    intro _ γ w ha
    exact (ih γ w ha).equal (by rw [test_one, test_one, h γ ⟨w,ha⟩])
  | fixBeta ih _ =>
    intro _ γ w a ha
    refine (ih γ w a ha).equal ?_
    simp only [test_ssubst, test]
    exact unroll _ _ _
  | fixNat ih _ =>
    intro _ γ w a ha
    refine (ih γ w a ha).equal ?_
    simp only [test, test_ssubst]
    rw [← assoc, ← natural]
    rfl
  | fixDiag ih _ =>
    intro _ γ w a ha
    refine (ih γ w a ha).equal ?_
    simp only [test, test_ssubst, then_ret]
    rw [diagonal]
    rfl
  | fixUnique _ _ wf _ ih ik => exact fixed_unique wf ih ik
  | @congInhale _ _ _ _ _ P _ _ _ ih =>
    intro b γ w ha
    simp only [test]
    by_cases h : ∃ a, emp ∈ P.sat (γ,a)
    · obtain ⟨a, hp, e⟩ := select_some h mark
      rw [e, ret_then, ret_then]
      exact (ih b (γ,a) w (lift_at hp ha)).drop
    · rw [select_none h]
      exact ⟨id, .eq _⟩
  | congExhale v h ih =>
    intro b γ w ha
    obtain ⟨q, hq, hf⟩ := lifted ha
    simp only [test]
    by_cases k : q = emp
    · subst q
      rw [remove_emp (a := I.val v γ) hq (h γ), ret_then, ret_then]
      exact (ih b (γ,I.val v γ) w ⟨hf rfl, eqTop (T := T) v γ w⟩).drop
    · rw [remove_nonempty (a := I.val v γ) hq k (h γ)]
      exact ⟨id, .eq _⟩
  | congObserve v h ih =>
    intro b γ w ha
    obtain ⟨q, hq, _⟩ := lifted ha
    simp only [test]
    rw [witness_fun (a := I.val v γ) hq (h γ), ret_then, ret_then]
    exact (ih b (γ,I.val v γ) w ⟨ha, eqTop (T := T) v γ w⟩).drop
  | congNew ih => exact fun b γ w ha => (ih b (γ,_) w ⟨ha,new_fresh _⟩).drop
  | ghostAssnInhale _ h ih | ghostAssnExhale _ h ih | ghostAssnObserve _ h ih =>
    exact fun _ γ w ha => (ih γ w ha).equal (by simp only [test, remove, witness, select, h])
  | congFork | congJoin | congDetach | congNewlock | congAcquire | congRelease | congDestroy =>
    exact fun _ _ _ _ => ⟨id, .eq _⟩
  | law h ht hr hs => exact laws noAx h ht hr hs

theorem test_rules (post : Admissible o Sg)
    (fresh : ∀ f, ¬ Sg.fresh f)
    (noAx : ∀ {Γ l} (L : LTyR T.parts Γ l) r s P, ¬ Ax L r s P)
    {j : CJudg T 𝓔} (d : CDer Sg 𝓔 Ax j) : Holds o j := by
  exact CDerOn.induction_step (motive := Holds o)
    (fun _ _ _ hs => test_step post fresh noAx (hs.mono (fun _ h => h.2))) d.toOn

omit [Peak 𝔸 W] [Subsingleton (I.base I.loc)] in
private theorem choice (r s : CTm T Γ l .reg) (γ : I.env Γ) :
    test o (CTm.choice r s) γ () = test o r γ () := by
  have e : select (Assn.emp (I := I) (Γ := .sum .unit .unit :: Γ)) γ mark =
      ret (Sum.inl PUnit.unit) := by
    change pick (fun _ : PUnit ⊕ PUnit => (emp : W) = emp) mark = _
    simp [pick, chooseValue]
  simp only [CTm.choice, test, e, ret_then, Model.val_var]
  change test o ((r.wk (A := .sum .unit .unit)).wk (A := .unit)) ((γ, Sum.inl ()), ()) () = _
  rw [test_wk, test_wk]

theorem test_det (post : Admissible o Sg)
    (fresh : ∀ f, ¬ Sg.fresh f)
    (noAx : ∀ {Γ l} (L : LTyR T.parts Γ l) r s P, ¬ Ax L r s P)
    {j : CJudg T 𝓔} (d : DeterministicRule.Der Sg 𝓔 Ax j) : Holds o j := by
  induction d with
  | rule h _ ih => exact test_step post fresh noAx (h.mono ih)
  | det _ _ _ _ _ _ _ _ ih =>
    intro hb γ w hw
    simpa only [choice] using ih hb γ w hw

end SSA.RestrictiveTest
