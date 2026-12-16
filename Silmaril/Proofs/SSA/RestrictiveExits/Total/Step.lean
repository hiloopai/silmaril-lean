module

public import Silmaril.Proofs.SSA.RestrictiveExits.Total.Laws
public import Silmaril.SSA.DeterministicRule.Defs

/-! Joint induction over the actual pinned typing and equality rules. -/

@[expose] public section
namespace SSA.TotalTest

open RestrictiveTest (Answer Oracle Peak NoFormula adm select_some select_none lift_at
  available remove_emp remove_nonempty witness_fun lifted new_fresh total remove witness select)
open Ref Nom SepAlg RestrictiveTest.Answer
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

structure Admissible (o : Oracle I) (Sg : Specs I) : Prop where
  keep : ∀ f a g q b, q ∈ (Sg.sp f).pre a g → q ∈ (Sg.sp f).post a g (reply o f b)
  lose : ∀ f a g q b, q ∈ (Sg.sp f).pre a g → o.enabled f = true →
    q ≠ emp ∧ emp ∈ (Sg.sp f).post a g (reply o f b)

def Guard (Z : Zone 𝔸 W) : CJudg T 𝓔 → Prop
  | .reg _ _ (.exhale _ P _) _ _ =>
    (∀ γ, (P.fam γ).Determinate) → ∀ γ a u, u ∈ P.sat (γ,a) → Z.ok u → u = emp
  | _ => True

variable {Z : Zone 𝔸 W} [Peak 𝔸 W] [Subsingleton (I.base I.loc)]

theorem test_step (nf : NoFormula T) (post : Admissible o Sg)
    (fresh : ∀ f, ¬ Sg.fresh f)
    (noAx : ∀ {Γ l} (L : LTyR T.parts Γ l) r s P, ¬ Ax L r s P)
    {j : CJudg T 𝓔} {c : CRule} (d : CStep Sg 𝓔 Ax (Holds Z o) c j) (guard : Guard Z j) : Holds Z o j := by
  cases d with
  | stoup => exact fun _ _ _ _ h => ⟨h, fun _ => rfl, id⟩
  | fst _ ih => exact fun γ w z a => ih γ w z (.inl a)
  | snd _ ih => exact fun γ w z a => ih γ w z (.inr a)
  | pair _ ih ik => exact fun γ w z a => by cases a <;> first | apply ih γ w z | apply ik γ w z
  | top => exact fun _ _ _ a => a.elim
  | lam _ ih => exact fun γ w z a ha => (ih (γ,a) w z ha).drop
  | fix ih ik => exact fixed ih ik
  | fixTotal _ _ wf ih ik => exact fixed_total wf ih ik
  | sletLab _ ih ik => exact fun γ w z a ha => Good.then (ik γ w z a ha) (ih γ w z)
  | sletReg _ ih ik => exact fun γ w z ha => Good.then (ik γ w z ha) (ih γ w z)
  | forgetLab ih => exact fun γ w z a ha => (ih γ w z a ha).safe
  | forgetReg ih => exact fun γ w z ha => (ih γ w z ha).safe
  | subLab _ ih h => exact fun γ w z a ha => ih γ w z a (h.sound.1 γ a ha)
  | narrowLab _ ih h => exact fun γ w z a ha => (ih γ w z a ha).narrow h
  | narrowReg _ ih h => exact fun γ w z ha => (ih γ w z ha).narrow h
  | meet _ ih ik =>
    intro γ w z a ha
    rw [LTyR.at_meet] at ha
    exact ha.elim (ih γ w z a) (ik γ w z a)
  | frameLab _ ih _ =>
    intro γ w z a ha
    rw [LTyR.at_star] at ha
    obtain ⟨u,v,hu,hv,hj⟩ := ha
    exact (ih γ u (Z.down hj.1.1 z) a hu).frame hv hj
  | frameReg _ ih _ =>
    rintro γ w z ⟨u,v,hu,hv,hj⟩
    exact (ih γ u (Z.down hj.1.1 z) hu).frame hv hj
  | exLab _ ih =>
    intro γ w z a ha
    rw [LTyR.at_ex] at ha
    obtain ⟨x,hx⟩ := ha
    rw [← test_wk o _ γ x]
    exact (ih (γ,x) w z a hx).drop
  | exReg _ ih =>
    rintro γ w z ⟨a,ha⟩
    rw [← test_wk o _ γ a]
    exact (ih (γ,a) w z ha).drop
  | app _ ih v _ => exact fun γ w z ha => ih γ w z (I.val v γ) (substEq ha)
  | @let_ _ _ _ _ _ _ v _ _ ih =>
    exact fun γ w z ha => (ih (γ,I.val v γ) w z ⟨ha,eqTop (T := T) v γ w⟩).drop
  | @letpair _ _ _ _ _ _ _ v _ _ ih =>
    exact fun γ w z ha => (ih ((γ,(I.val v γ).1),(I.val v γ).2) w z ⟨ha,pairTop (T := T) v γ w⟩).drop.drop
  | @case _ _ _ _ _ _ _ v _ _ _ _ ih ik =>
    intro γ w z ha
    simp only [test]
    cases e : I.val v γ with
    | inl a => exact (ih (γ,a) w z ⟨ha, (T.val_eq v γ).trans e⟩).drop
    | inr a => exact (ik (γ,a) w z ⟨ha, (T.val_eq v γ).trans e⟩).drop
  | abort _ v => exact fun γ => (I.val v γ).elim
  | conseq _ ih h => exact fun γ w z ha => ih γ w z (h γ ha)
  | or _ ih ik => exact fun γ w z ha => ha.elim (ih γ w z) (ik γ w z)
  | bot => exact fun _ _ _ h => h.elim
  | @op μ Γ l L f v e F r ε ih =>
    rintro γ w z ⟨q, d, hq, hd, hj⟩
    exact (ih (γ, reply o f (boundNext r)) w z ⟨q, d, ⟨post.keep f _ _ _ _ hq.1, hq.2⟩, hd, hj⟩).drop
  | opFresh _ _ _ h | congOpFresh _ _ h => exact (fresh _ h).elim
  | @inhale _ _ _ _ P _ _ _ ih =>
    intro γ w z ha
    simp only [test]
    by_cases h : ∃ a, emp ∈ P.sat (γ,a)
    · obtain ⟨a, hp, e⟩ := select_some h mark
      rw [e, ret_then]
      exact (ih (γ,a) w z (lift_at hp ha)).drop
    · rw [select_none h]
      exact id
  | inhaleTotal h ih =>
    intro γ w z ha
    obtain ⟨a, hp, e⟩ := select_some (available (I := I) (γ := γ) h) mark
    simp only [test, e, ret_then]
    exact (ih (γ,a) w z (lift_at hp ha)).drop
  | exhale _ v h ih =>
    intro γ w z ha
    obtain ⟨q,d,hq,hd,j⟩ := ha
    have em := guard h γ (I.val v γ) _ hq.1 (Z.down j.1.1 z)
    have eq : q = emp := Prod.ext (Prod.ext em hq.2.1) hq.2.2
    subst q
    obtain rfl := join_func j (join_comm (join_emp d))
    simp only [test]
    rw [remove_emp (a := I.val v γ) hq.1 (h γ), ret_then]
    exact (ih (γ,I.val v γ) _ z ⟨hd, eqTop (T := T) v γ _⟩).drop
  | observe _ v h ih =>
    intro γ w z ha
    obtain ⟨q, hq, _⟩ := lifted ha
    simp only [test]
    rw [witness_fun (a := I.val v γ) hq (h γ), ret_then]
    exact (ih (γ,I.val v γ) w z ⟨ha, eqTop (T := T) v γ w⟩).drop
  | new _ ih => exact fun γ w z ha => (ih (γ,_) w z ⟨ha, new_fresh _⟩).drop
  | fork | forkTotal | join | joinTotal | detach | newlock | acquire | acquire1 | release | destroy =>
    intro γ
    exact (nf (by assumption) γ).elim
  | subEffectReg _ ih _ | eqEffectReg _ ih _ _ => exact ih
  | thenReg _ ih δ => exact fun γ w z ha => (ih γ w z ha).seq _
  | thenLab _ ih δ =>
    intro γ w z a ha
    rw [LTyR.at_seq] at ha
    exact (ih γ w z a ha).seq _
  | @roInv _ _ _ L _ _ _ ih _ F _ _ =>
    rintro γ w z ⟨u,v,⟨ha,hf⟩,hv,hj⟩
    have val := ih γ u (Z.down hj.1.1 z) ha
    have val' : Valid (L.and F) γ u _ _ :=
      val.map (fun _ hx => by rw [adm, LTyR.at_and]; exact ⟨hx, hf⟩)
    exact (val'.frame hv hj).seq _
  | eqEffectLab _ ih h _ _ =>
    exact fun γ w z a ha => ih γ w z a (by rwa [LTyR.at_eq_of_set_eq h])
  | reflReg ih => exact fun γ w z ha => (ih γ w z ha).equal rfl
  | reflLab ih => exact fun γ w z a ha => (ih γ w z a ha).equal rfl
  | symmReg ih => exact fun γ w z ha => Match.symm (ih γ w z ha)
  | symmLab ih => exact fun γ w z a ha => Match.symm (ih γ w z a ha)
  | transReg ih ik => exact fun γ w z ha => Match.trans (ih γ w z ha) (ik γ w z ha)
  | transLab ih ik => exact fun γ w z a ha => Match.trans (ih γ w z a ha) (ik γ w z a ha)
  | eqConseq ih h => exact fun γ w z ha => ih γ w z (h γ ha)
  | eqNarrowReg ih h => exact fun γ w z ha => (ih γ w z ha).map (h.sound.1 γ)
  | eqOr ih ik => exact fun γ w z ha => ha.elim (ih γ w z) (ik γ w z)
  | eqEx ih =>
    rintro γ w z ⟨a,ha⟩
    have h := (ih (γ,a) w z ha).drop
    rw [test_wk, test_wk] at h
    exact h
  | eqBot => exact fun _ _ _ h => h.elim
  | eqFrameReg ih _ =>
    rintro γ w z ⟨u,v,hu,hv,hj⟩
    exact (ih γ u (Z.down hj.1.1 z) hu).frame hv hj
  | effReg ih e =>
    exact fun γ w z ha => (ih γ w z ha).map fun _ => by rw [LTyR.at_eq_of_set_eq e]
  | eqSubLab ih h => exact fun γ w z a ha => ih γ w z a (h.sound.1 γ a ha)
  | eqNarrowLab ih h => exact fun γ w z a ha => (ih γ w z a ha).map (h.sound.1 γ)
  | eqFrameLab ih _ =>
    intro γ w z a ha
    rw [LTyR.at_star] at ha
    obtain ⟨u,v,hu,hv,hj⟩ := ha
    exact (ih γ u (Z.down hj.1.1 z) a hu).frame hv hj
  | effLab ih e h =>
    intro γ w z a ha
    rw [← LTyR.at_eq_of_set_eq h] at ha
    exact (ih γ w z a ha).map fun _ => by rw [LTyR.at_eq_of_set_eq e]
  | congFst ih => exact fun γ w z a => ih γ w z (.inl a)
  | congSnd ih => exact fun γ w z a => ih γ w z (.inr a)
  | congPair ih ik =>
    intro γ w z a
    cases a <;> first | apply ih γ w z | apply ik γ w z
  | congLam _ ih => exact fun γ w z a ha => (ih (γ,a) w z ha).drop
  | congFix ih ik => exact fixed_eq ih ik
  | congSletLab ih ik => exact fun γ w z a ha => (ik γ w z a ha).bind z (ih γ)
  | congSletReg ih ik => exact fun γ w z ha => (ik γ w z ha).bind z (ih γ)
  | congApp ih v => exact fun γ w z ha => ih γ w z (I.val v γ) (substEq ha)
  | @congLet _ _ _ _ _ _ v _ _ ih =>
    exact fun γ w z ha => (ih (γ,I.val v γ) w z ⟨ha,eqTop (T := T) v γ w⟩).drop
  | @congLetpair _ _ _ _ _ _ _ v _ _ ih =>
    exact fun γ w z ha => (ih ((γ,(I.val v γ).1),(I.val v γ).2) w z
      ⟨ha,pairTop (T := T) v γ w⟩).drop.drop
  | @congCase _ _ _ _ _ _ _ v _ _ _ _ ih ik =>
    intro γ w z ha
    simp only [test]
    cases e : I.val v γ with
    | inl a => exact (ih (γ,a) w z ⟨ha, (T.val_eq v γ).trans e⟩).drop
    | inr a => exact (ik (γ,a) w z ⟨ha, (T.val_eq v γ).trans e⟩).drop
  | @congOp _ Γ l L f v e F r s ih =>
    rintro γ w z ⟨q, d, hq, hd, hj⟩
    have keep (b : Bool) :=
      (ih (γ, reply o f b) w z ⟨q, d, ⟨post.keep f _ _ _ b hq.1, hq.2⟩, hd, hj⟩).drop
    by_cases hf : o.enabled f = true
    · have lose (b : Bool) := (ih (γ, reply o f b) d (Z.down (join_comm hj.1.1) z)
        (lift_at (post.lose f _ _ _ b hq.1 hf).2 hd)).drop
      have lt : RestrictiveTest.less (T := T) d w := ⟨q, (post.lose f _ _ _ true hq.1 hf).1, hj⟩
      exact ⟨(keep _).left, (keep _).right,
        .hidden (hidden_of_safe lt (lose _).left) (hidden_of_safe lt (lose _).right)⟩
    · have he : o.enabled f = false := Bool.eq_false_iff.mpr hf
      simpa only [test, reply, he, Bool.false_and, Bool.false_eq_true, ↓reduceIte] using keep false
  | andBeta1 _ ih | andBeta2 _ ih => exact fun γ w z a ha => (ih γ w z a ha).equal rfl
  | andEta ih _ =>
    exact fun γ w z a ha => (ih γ w z a ha).equal (by cases a <;> rfl)
  | topEta => exact fun _ _ _ a => a.elim
  | arrEta ih _ =>
    exact fun γ w z a ha => (ih γ w z a ha).equal (by simp only [test, Model.val]; rw [test_wk]; rfl)
  | stoupBetaLab ih _ =>
    exact fun γ w z a ha => (ih γ w z a ha).equal (by rw [test_ssubst]; rfl)
  | stoupBetaReg ih _ =>
    exact fun γ w z ha => (ih γ w z ha).equal (by rw [test_ssubst]; rfl)
  | arrBeta ih _ | letBeta ih _ | sumBetaL ih _ | sumBetaR ih _ =>
    exact fun γ w z ha => (ih γ w z ha).equal (by rw [test_one]; first | rfl | simp [test, Model.val])
  | prodBeta ih _ =>
    intro γ w z ha
    refine (ih γ w z ha).equal ?_
    rw [CTm.subst₂, test_subst, I.substEnv_cons, I.substEnv_cons, I.substEnv_id]
    simp [test, Model.val]
  | prodEta ih _ =>
    intro γ w z ha
    refine (ih γ w z ha).equal ?_
    simp only [test, test_subst]
    rw [Subst.pair, I.substEnv_cons, I.substEnv_wk₂]
    simp [Model.val, Model.substEnv_cons, Model.substEnv_id]
    rfl
  | @sumEta _ _ _ _ _ _ _ _ _ v _ ih _ =>
    intro γ w z ha
    refine (ih γ w z ha).equal ?_
    simp only [test, test_one]
    cases I.val v γ <;> simp only [Sum.elim_inl, Sum.elim_inr] <;>
      rw [CTm.substTop, test_subst, I.substEnv_cons, I.substEnv_wk] <;> simp [Model.val] <;> rfl
  | zeroEta v => exact fun γ => (I.val v γ).elim
  | rewrite _ h ih _ =>
    intro γ w z ha
    exact (ih γ w z ha).equal (by rw [test_one, test_one, h γ ⟨w,ha⟩])
  | fixBeta ih _ =>
    intro γ w z a ha
    refine (ih γ w z a ha).equal ?_
    simp only [test_ssubst, test]
    exact unroll _ _ _
  | fixNat ih _ =>
    intro γ w z a ha
    refine (ih γ w z a ha).equal ?_
    simp only [test, test_ssubst]
    rw [← assoc, ← natural]
    rfl
  | fixDiag ih _ =>
    intro γ w z a ha
    refine (ih γ w z a ha).equal ?_
    simp only [test, test_ssubst, then_ret]
    rw [diagonal]
    rfl
  | fixUnique _ _ wf _ ih ik => exact fixed_unique wf ih ik
  | @congInhale _ _ _ _ _ P _ _ _ ih =>
    intro γ w z ha
    simp only [test]
    by_cases h : ∃ a, emp ∈ P.sat (γ,a)
    · obtain ⟨a, hp, e⟩ := select_some h mark
      rw [e, ret_then, ret_then]
      exact (ih (γ,a) w z (lift_at hp ha)).drop
    · rw [select_none h]
      exact ⟨id, id, .eq _⟩
  | congExhale v h ih =>
    intro γ w z ha
    obtain ⟨q, hq, hf⟩ := lifted ha
    simp only [test]
    by_cases k : q = emp
    · subst q
      rw [remove_emp (a := I.val v γ) hq (h γ), ret_then, ret_then]
      exact (ih (γ,I.val v γ) w z ⟨hf rfl, eqTop (T := T) v γ w⟩).drop
    · rw [remove_nonempty (a := I.val v γ) hq k (h γ)]
      exact ⟨id, id, .eq _⟩
  | congObserve v h ih =>
    intro γ w z ha
    obtain ⟨q, hq, _⟩ := lifted ha
    simp only [test]
    rw [witness_fun (a := I.val v γ) hq (h γ), ret_then, ret_then]
    exact (ih (γ,I.val v γ) w z ⟨ha, eqTop (T := T) v γ w⟩).drop
  | congNew ih => exact fun γ w z ha => (ih (γ,_) w z ⟨ha,new_fresh _⟩).drop
  | ghostAssnInhale _ h ih | ghostAssnExhale _ h ih | ghostAssnObserve _ h ih =>
    exact fun γ w z ha => (ih γ w z ha).equal (by simp only [test, remove, witness, select, h])
  | congFork | congJoin | congDetach | congNewlock | congAcquire | congRelease | congDestroy =>
    exact fun _ _ _ _ => ⟨id, id, .eq _⟩
  | law h ht hr hs => exact laws nf noAx h ht hr hs

end SSA.TotalTest
