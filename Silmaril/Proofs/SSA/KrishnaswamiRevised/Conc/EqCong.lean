module

public import Silmaril.SSA.Krishnaswami.Conc.EqCong.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Conc.EqSem.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/EqCong.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {Γ : Ctx S} {E : EqSemRev T} {l : S.LTy}
  {L : LTyR T.parts Γ l}

variable (hE : I.mach.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W)

include hE hW1

theorem CEqRegRev.proof_op (hI : I.mach.NoInvent) (hL : ∀ a, I.mach.LocalAct a) {f : S.EOp}
    (sp : Spec I f) {fr : Prop} (hsp : sp.Valid fr) (v : Tm S .pure Γ (S.esrc f))
    (e : Tm S .pure Γ sp.G) {F : CAssn T Γ} {r r' : CTm T (S.etrg f :: Γ) l .reg}
    (hr : CEqRegRev E L.wk r r' ((liftA T (sp.postAt v e)).star F.wk)) :
    CEqRegRev E L (.op f v r) (.op f v r') ((liftA T (sp.preAt v e)).star F) :=
  CEqRegRev.seq hE hW1 (φ := Fx.none)
    (CValidRegRev.op hE hW1 hI hL sp hsp v e (CValidRegRev.retVar _ _))
    (fun γ => (bind_retVar (Tree.thrF (𝔸 := 𝔸) (Fml := T.Fml) (I.act f (I.val v γ))) id γ
      fun a => r.den (γ, a)).symm)
    (fun γ => (bind_retVar (Tree.thrF (𝔸 := 𝔸) (Fml := T.Fml) (I.act f (I.val v γ))) id γ
      fun a => r'.den (γ, a)).symm) hr

theorem CEqRegRev.proof_opFresh (hI : I.mach.NoInvent) (hL : ∀ a, I.mach.LocalAct a) {f : S.EOp}
    (sp : Spec I f) (hsp : sp.Valid True) (v : Tm S .pure Γ (S.esrc f))
    (e : Tm S .pure Γ sp.G) {F : CAssn T Γ} {r r' : CTm T (S.etrg f :: Γ) l .reg}
    (hr : CEqRegRev E L.wk r r' (((liftA T (sp.postAt v e)).star F.wk).and Assn.fresh)) :
    CEqRegRev E L (.op f v r) (.op f v r') ((liftA T (sp.preAt v e)).star F) :=
  CEqRegRev.seq hE hW1 (φ := Fx.none)
    (CValidRegRev.opFresh hE hW1 hI hL sp hsp v e (CValidRegRev.retVar _ _))
    (fun γ => (bind_retVar (Tree.thrF (𝔸 := 𝔸) (Fml := T.Fml) (I.act f (I.val v γ))) id γ
      fun a => r.den (γ, a)).symm)
    (fun γ => (bind_retVar (Tree.thrF (𝔸 := 𝔸) (Fml := T.Fml) (I.act f (I.val v γ))) id γ
      fun a => r'.den (γ, a)).symm) hr

theorem CEqRegRev.proof_inhale {A : S.Ty} {P : Assn I (A :: Γ)} {F : CAssn T Γ}
    {r r' : CTm T (A :: Γ) l .reg} (hr : CEqRegRev E L.wk r r' ((liftA T P).star F.wk)) :
    CEqRegRev E L (.inhale A P r) (.inhale A P r') F :=
  CEqRegRev.seq hE hW1 (φ := Fx.none) (r := r) (r' := r')
    (CValidRegRev.inhale hE hW1 (P := P) (CValidRegRev.retVar _ _))
    (fun γ => (bind_retVar (Tree.thrF (𝔸 := 𝔸) (Fml := T.Fml) (I.inhale A (P.fam γ))) id γ
      fun a => r.den (γ, a)).symm)
    (fun γ => (bind_retVar (Tree.thrF (𝔸 := 𝔸) (Fml := T.Fml) (I.inhale A (P.fam γ))) id γ
      fun a => r'.den (γ, a)).symm) hr

theorem CEqRegRev.proof_exhale {A : S.Ty} {P : Assn I (A :: Γ)} {F : CAssn T Γ}
    {r r' : CTm T (A :: Γ) l .reg} (e : Tm S .pure Γ A) (hdet : ∀ γ, (P.fam γ).Determinate)
    (hr : CEqRegRev E L.wk r r' (F.wk.and (Assn.eqTop e))) :
    CEqRegRev E L (.exhale A P r) (.exhale A P r') ((liftA T (P.subst e)).star F) :=
  CEqRegRev.seq hE hW1 (φ := Fx.none) (CValidRegRev.exhale hE hW1 e hdet (CValidRegRev.retVar _ _))
    (fun γ => (bind_retVar (Tree.thrF (𝔸 := 𝔸) (Fml := T.Fml) (I.exhale A (P.fam γ))) id γ
      fun a => r.den (γ, a)).symm)
    (fun γ => (bind_retVar (Tree.thrF (𝔸 := 𝔸) (Fml := T.Fml) (I.exhale A (P.fam γ))) id γ
      fun a => r'.den (γ, a)).symm) hr

theorem CEqRegRev.proof_observe {A : S.Ty} {P : Assn I (A :: Γ)} {F : CAssn T Γ}
    {r r' : CTm T (A :: Γ) l .reg} (e : Tm S .pure Γ A) (hfun : ∀ γ, (P.fam γ).Functional)
    (hr : CEqRegRev E L.wk r r' (((liftA T (P.subst e)).star F).wk.and (Assn.eqTop e))) :
    CEqRegRev E L (.observe A P r) (.observe A P r') ((liftA T (P.subst e)).star F) :=
  CEqRegRev.seq hE hW1 (φ := Fx.none) (CValidRegRev.observe hE hW1 e hfun (CValidRegRev.retVar _ _))
    (fun γ => (bind_retVar (Tree.thrF (𝔸 := 𝔸) (Fml := T.Fml) (I.observe A (P.fam γ))) id γ
      fun a => r.den (γ, a)).symm)
    (fun γ => (bind_retVar (Tree.thrF (𝔸 := 𝔸) (Fml := T.Fml) (I.observe A (P.fam γ))) id γ
      fun a => r'.den (γ, a)).symm) hr

theorem CEqRegRev.proof_new {P : CAssn T Γ} {r r' : CTm T (.base I.loc :: Γ) l .reg}
    (hr : CEqRegRev E L.wk r r' (P.wk.and Assn.fresh)) : CEqRegRev E L (.new r) (.new r') P :=
  CEqRegRev.seq hE hW1 (φ := Fx.none) (r := r) (r' := r')
    (CValidRegRev.new hE hW1 (CValidRegRev.retVar _ _))
    (fun γ => (bind_retVar (Tree.thrF (𝔸 := 𝔸) (Fml := T.Fml) I.new)
      (A := .base I.loc) (fun x : 𝔸 => I.ofName x) γ
      fun a => r.den (γ, a)).symm)
    (fun γ => (bind_retVar (Tree.thrF (𝔸 := 𝔸) (Fml := T.Fml) I.new)
      (A := .base I.loc) (fun x : 𝔸 => I.ofName x) γ
      fun a => r'.den (γ, a)).symm) hr

theorem CEqRegRev.proof_join {Q : FmlIn T Γ} {F : CAssn T Γ} {v : Tm S .pure Γ (.base T.tid)}
    {r r' : CTm T Γ l .reg} (hr : CEqRegRev E L r r' (Q.assn.star F)) :
    CEqRegRev E L (.join v r) (.join v r') ((handle v Q).star F) :=
  CEqRegRev.seqU hE hW1 (φ := Fx.none) (CValidRegRev.join hW1 (CValidRegRev.retUnit _ _))
    (fun γ => (bind_retUnit (Tree.thrOp (S := I.sig) (Fml := T.Fml) .join
      (T.tidN.nm (I.val v γ))) γ (r.den γ)).symm)
    (fun γ => (bind_retUnit (Tree.thrOp (S := I.sig) (Fml := T.Fml) .join
      (T.tidN.nm (I.val v γ))) γ (r'.den γ)).symm) hr

theorem CEqRegRev.proof_detach {Q : FmlIn T Γ} {F : CAssn T Γ} {v : Tm S .pure Γ (.base T.tid)}
    {r r' : CTm T Γ l .reg} (he : ∀ γ, ∀ pq ∈ T.sem (Q.at γ), pq = emp)
    (hr : CEqRegRev E L r r' F) : CEqRegRev E L (.detach v r) (.detach v r') ((handle v Q).star F) :=
  CEqRegRev.seqU hE hW1 (φ := Fx.none) (CValidRegRev.detach hW1 he (CValidRegRev.retUnit _ _))
    (fun γ => (bind_retUnit (Tree.thrOp (S := I.sig) (Fml := T.Fml) .detach
      (T.tidN.nm (I.val v γ))) γ (r.den γ)).symm)
    (fun γ => (bind_retUnit (Tree.thrOp (S := I.sig) (Fml := T.Fml) .detach
      (T.tidN.nm (I.val v γ))) γ (r'.den γ)).symm) hr

theorem CEqRegRev.proof_newlock {R : FmlIn T Γ} {F : CAssn T Γ} {r r' : CTm T (.base T.lck :: Γ) l .reg}
    (hR : ∀ γ, Precise T.sem (R.at γ))
    (hr : CEqRegRev E L.wk r r' ((lockARev 1 one_pos (le_refl 1) (.var .z) R.wk).star F.wk)) :
    CEqRegRev E L (.newlock R r) (.newlock R r') (R.assn.star F) :=
  CEqRegRev.seq hE hW1 (φ := Fx.none) (r := r) (r' := r')
    (CValidRegRev.newlock hW1 hR (CValidRegRev.retVar _ _))
    (fun γ => (bind_retVar (Tree.thrOp (S := I.sig) (Fml := T.Fml) .newlock (R.at γ))
      (A := .base T.lck) T.lckN.of γ fun a => r.den (γ, a)).symm)
    (fun γ => (bind_retVar (Tree.thrOp (S := I.sig) (Fml := T.Fml) .newlock (R.at γ))
      (A := .base T.lck) T.lckN.of γ fun a => r'.den (γ, a)).symm) hr

theorem CEqRegRev.proof_acquire {R : FmlIn T Γ} {F : CAssn T Γ} {v : Tm S .pure Γ (.base T.lck)}
    {r r' : CTm T Γ l .reg} {m : WithTop ℕ} {O : Finset ℕ} {x : ℚ} {hx : 0 < x} {hx' : x ≤ 1}
    (hr : CEqRegRev E L r r' ((((obsA T Γ m (insert R.lv O)).star R.assn).star
      (heldARev x hx hx' v R)).star F)) :
    CEqRegRev E L (.acquire v r) (.acquire v r') (((obsA T Γ m O).star (lockARev x hx hx' v R)).star F) :=
  CEqRegRev.seqU hE hW1 (φ := Fx.none) (CValidRegRev.acquire hW1 (CValidRegRev.retUnit _ _))
    (fun γ => (bind_retUnit (Tree.thrOp (S := I.sig) (Fml := T.Fml) .acquire
      (T.lckN.nm (I.val v γ))) γ (r.den γ)).symm)
    (fun γ => (bind_retUnit (Tree.thrOp (S := I.sig) (Fml := T.Fml) .acquire
      (T.lckN.nm (I.val v γ))) γ (r'.den γ)).symm) hr

theorem CEqRegRev.proof_release {R : FmlIn T Γ} {F : CAssn T Γ} {v : Tm S .pure Γ (.base T.lck)}
    {r r' : CTm T Γ l .reg} {m : WithTop ℕ} {O : Finset ℕ} {x : ℚ} {hx : 0 < x} {hx' : x ≤ 1}
    (hr : CEqRegRev E L r r' (((obsA T Γ m (O.erase R.lv)).star (lockARev x hx hx' v R)).star F)) :
    CEqRegRev E L (.release v r) (.release v r')
      ((((obsA T Γ m O).star R.assn).star (heldARev x hx hx' v R)).star F) :=
  CEqRegRev.seqU hE hW1 (φ := Fx.none) (CValidRegRev.release hW1 (CValidRegRev.retUnit _ _))
    (fun γ => (bind_retUnit (Tree.thrOp (S := I.sig) (Fml := T.Fml) .release
      (T.lckN.nm (I.val v γ))) γ (r.den γ)).symm)
    (fun γ => (bind_retUnit (Tree.thrOp (S := I.sig) (Fml := T.Fml) .release
      (T.lckN.nm (I.val v γ))) γ (r'.den γ)).symm) hr

theorem CEqRegRev.proof_destroy {R : FmlIn T Γ} {F : CAssn T Γ} {v : Tm S .pure Γ (.base T.lck)}
    {r r' : CTm T Γ l .reg} (hr : CEqRegRev E L r r' (R.assn.star F)) :
    CEqRegRev E L (.destroy v r) (.destroy v r') ((lockARev 1 one_pos (le_refl 1) v R).star F) :=
  CEqRegRev.seqU hE hW1 (φ := Fx.none) (CValidRegRev.destroy hW1 (CValidRegRev.retUnit _ _))
    (fun γ => (bind_retUnit (Tree.thrOp (S := I.sig) (Fml := T.Fml) .destroy
      (T.lckN.nm (I.val v γ))) γ (r.den γ)).symm)
    (fun γ => (bind_retUnit (Tree.thrOp (S := I.sig) (Fml := T.Fml) .destroy
      (T.lckN.nm (I.val v γ))) γ (r'.den γ)).symm) hr

theorem CEqRegRev.proof_fork {P Q : FmlIn T Γ} {F : CAssn T Γ} {φ : Fx}
    {c c' : CTm T Γ (.arr .unit) .reg} {r r' : CTm T (.base T.tid :: Γ) l .reg}
    (hP : ∀ γ, Precise T.sem (P.at γ))
    (hc : CEqRegRev E (.arr .unit ((obsAny T (.unit :: Γ)).star Q.wk.assn) φ) c c'
      ((obsA T Γ Q.lv ∅).star P.assn))
    (hr : CEqRegRev E L.wk r r' ((handle (.var .z) Q.wk).star F.wk)) :
    CEqRegRev E L (.fork P Q c r) (.fork P Q c' r') (P.assn.star F) := fun γ q hq D hD hqD => by
  have hn := (CValidRegRev.fork hW1 hP hc.left hr.left γ q hq D hD hqD).names hE hW1 hD hqD
  have hn' := (CValidRegRev.fork hW1 hP hc.right hr.right γ q hq D hD hqD).names hE hW1 hD hqD
  obtain ⟨q₁, f, ⟨hq₁, hn₁⟩, hf, hj⟩ := hq
  have hqD' := hqD
  rw [psupp hW1 hj.1] at hqD'
  have hq₁D : supp (𝔸 := 𝔸) q₁.1 ⊆ D := Finset.union_subset_left hqD'
  have hfD : supp (𝔸 := 𝔸) f.1 ⊆ D := Finset.union_subset_right hqD'
  have hq2 : q.2 = f.2 := by
    have := hj.2
    rw [hn₁] at this
    exact join_func this (Obs.join_none_left f.2)
  -- the split of the part is the one of the typing
  have hsplit : ∀ pc pp : Part 𝔸 W T.Fml, pc ∈ T.sem (P.at γ) → Join pc pp q.1 →
      pc = q₁.1 ∧ pp = f.1 := fun pc pp hpc hjp => by
    have e1 : pc = q₁.1 := hP γ q.1 pc q₁.1 hpc hq₁ ⟨pp, join_comm hjp⟩ ⟨f.1, join_comm hj.1⟩
    subst e1
    exact ⟨rfl, join_cancel (join_comm hjp) (join_comm hj.1)⟩
  unfold RelAtRev
  rw [CTm.den_fork] at hn hn'
  rw [CTm.den_fork, CTm.den_fork]
  refine E.fork (monotone_namesPost _) monotone_const hqD hn hn'
    (fun a _ pc pp hpc hjp => ?_) (fun a _ pc pp pp' hpc hjp hpp => ?_)
  · -- the children
    obtain ⟨rfl, -⟩ := hsplit pc pp hpc hjp
    have h0 := hc γ (q₁.1, Obs.obs Q.lv ∅) ⟨(emp, Obs.obs Q.lv ∅), (q₁.1, Obs.none),
      ⟨rfl, rfl⟩, ⟨hq₁, rfl⟩, join_obs q₁.1 _⟩ (insert a D) (hD.trans (Finset.subset_insert a D))
      (hq₁D.trans (Finset.subset_insert a D))
    refine E.bindN (sd := ∅) monotone_const monotone_const (fun π _ _ => Tree.smul_stopT π)
      (fun π _ _ => Tree.smul_stopT π) (Finset.empty_subset _)
      (hq₁D.trans (Finset.subset_insert a D)) h0 fun D' x p' _ _ hp'D hm => ?_
    obtain ⟨O', e, pq, ⟨he, -⟩, ⟨hpq, -⟩, hj'⟩ := hm
    have hp' : p' = pq.1 := by
      have h2 : Join e.1 pq.1 p' := hj'.1
      rw [he] at h2
      exact join_func h2 (join_comm (join_emp pq.1))
    refine E.refl monotone_const monotone_const hp'D ?_
    rw [Tree.stopT_eq]
    refine Machine.safeD_stopRev ?_ ?_
    · rw [← Tree.stopT_eq]
      exact Tree.supports_stopT _
    · rw [hp']
      exact hpq
  · -- the parents
    obtain ⟨rfl, rfl⟩ := hsplit pc pp hpc hjp
    have hsub : supp (𝔸 := 𝔸) ((γ, T.tidN.of a) : I.env (.base T.tid :: Γ)) ⊆ insert a D := by
      refine (Finset.subset_of_eq (supp_cons (A := .base T.tid) γ (T.tidN.of a))).trans ?_
      refine Finset.union_subset (hD.trans (Finset.subset_insert a D)) ((T.tidN.supp_of a).trans ?_)
      exact Finset.singleton_subset_iff.2 (Finset.mem_insert_self a D)
    have hppD : supp (𝔸 := 𝔸) pp' ⊆ insert a D := by
      rw [psupp hW1 hpp, supp_hdl]
      exact Finset.union_subset (hfD.trans (Finset.subset_insert a D))
        (Finset.insert_subset_insert a ((Q.supp_at γ).trans hD))
    have hh : ((hdl W a (Q.at γ), Obs.none) : LPart 𝔸 W T.Fml) ∈
        (handle (.var .z) Q.wk).sat ((γ, T.tidN.of a) : I.env (.base T.tid :: Γ)) := by
      refine ⟨?_, rfl⟩
      show hdl W a (Q.at γ) = hdl W (T.tidN.nm (I.val (.var .z)
        ((γ, T.tidN.of a) : I.env (.base T.tid :: Γ)))) (Q.at γ)
      rw [val_var_z, T.tidN.nm_of]
    have := hr (γ, T.tidN.of a) (pp', f.2)
      ⟨(hdl W a (Q.at γ), Obs.none), f, hh, hf, join_none (join_comm hpp) f.2⟩ (insert a D) hsub
      hppD
    unfold RelAtRev at this
    rw [postD_wk] at this
    rw [hq2]
    exact this

end Ref

end SSA
