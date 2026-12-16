module

public import Silmaril.SSA.KrishnaswamiDec16.Conc.EqCong.Thms
public import Silmaril.SSA.Krishnaswami9BA.Conc.EqSem.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/EqCong.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I} {Γ : Ctx S} {ξ : Comp Γ} {E : EqSemD16 T} {l : S.LTy}
  {L : LTyRD16 T.parts Γ l}

variable (hE : I.mach.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W)

include hE hW1

theorem CEqReg9BA.proof_op (hI : I.mach.NoInvent) (hL : ∀ a, I.mach.LocalAct a) {f : S.EOp}
    (sp : SpecD16 I f) {fr : Prop} (hsp : sp.Valid fr) (v : Tm S .pure ξ.ctx (S.esrc f))
    (e : Tm S .pure Γ sp.G) {F : CAssnD16 T Γ} {r r' : CTm9BA T (S.etrg f :: Γ) ξ.c l .reg}
    (hr : CEqReg9BA E L.wk r r' ((liftAD16 T (sp.postAt v.lg e)).star F.wk)) :
    CEqReg9BA E L (.op f v r) (.op f v r') ((liftAD16 T (sp.preAt v.lg e)).star F) :=
  CEqReg9BA.seq hE hW1 (φ := Fx.none)
    (SafeRel.ValidReg.op (R := scPart T) (scPart_opAt hE hW1 hI hL sp hsp) v e
      (CValidReg9BA.retVar _ _))
    (fun γ => (bind_retVar9BA (Tree.thrF (𝔸 := 𝔸) (Fml := T.Fml) (I.act f (I.val v.lg γ))) id γ
      fun a => r.den (γ, a)).symm)
    (fun γ => (bind_retVar9BA (Tree.thrF (𝔸 := 𝔸) (Fml := T.Fml) (I.act f (I.val v.lg γ))) id γ
      fun a => r'.den (γ, a)).symm) hr

theorem CEqReg9BA.proof_opFresh (hI : I.mach.NoInvent) (hL : ∀ a, I.mach.LocalAct a) {f : S.EOp}
    (sp : SpecD16 I f) (hsp : sp.Valid True) (v : Tm S .pure ξ.ctx (S.esrc f))
    (e : Tm S .pure Γ sp.G) {F : CAssnD16 T Γ} {r r' : CTm9BA T (S.etrg f :: Γ) ξ.c l .reg}
    (hr : CEqReg9BA E L.wk r r' (((liftAD16 T (sp.postAt v.lg e)).star F.wk).and AssnD16.fresh)) :
    CEqReg9BA E L (.op f v r) (.op f v r') ((liftAD16 T (sp.preAt v.lg e)).star F) :=
  CEqReg9BA.seq hE hW1 (φ := Fx.none)
    (SafeRel.ValidReg.opFresh (R := scPart T) (scPart_opAt hE hW1 hI hL sp hsp) trivial v e
      (CValidReg9BA.retVar _ _))
    (fun γ => (bind_retVar9BA (Tree.thrF (𝔸 := 𝔸) (Fml := T.Fml) (I.act f (I.val v.lg γ))) id γ
      fun a => r.den (γ, a)).symm)
    (fun γ => (bind_retVar9BA (Tree.thrF (𝔸 := 𝔸) (Fml := T.Fml) (I.act f (I.val v.lg γ))) id γ
      fun a => r'.den (γ, a)).symm) hr

theorem CEqReg9BA.proof_observe {A : S.Ty} {P : AssnD16 I (A :: Γ)} {F : CAssnD16 T Γ}
    {r r' : CTm9BA T (A :: Γ) ξ.g l .reg} (e : Tm S .pure Γ A)
    (hfun : ∀ γ, (((liftAD16 T (P.subst e)).star F).sat γ).Nonempty → (P.fam γ).Functional)
    (hr : CEqReg9BA E L.wk r r' (((liftAD16 T (P.subst e)).star F).wk.and (AssnD16.eqTop e))) :
    CEqReg9BA E L (.observe A P r) (.observe A P r') ((liftAD16 T (P.subst e)).star F) :=
  CEqReg9BA.seqT hE hW1 (φ := Fx.none)
    (c₀ := fun γ => Tree.thrF (𝔸 := 𝔸) (Fml := T.Fml) (I.observe A (P.fam γ)))
    (fun γ q hq D hD hqD => by
      have h : SafeAtD16 (LTyRD16.arr A
          (((liftAD16 T (P.subst e)).star F).wk.and (AssnD16.eqTop e)) Fx.none) γ D _ q :=
        scPart_observe hE hW1 e (d := Tree.ret) (hfun γ) (fun π _ x => Tree.smul_ret π x)
          (fun x q hq D hD hqD => by
            have := safeAt_ret _ Fx.none γ x hq hD hqD
            unfold SafeAtD16 at this
            rwa [postD_wkD16] at this) q hq D hD hqD
      rwa [Tree.bind_ret] at h)
    (fun _ => rfl) (fun _ => rfl) hr

theorem CEqReg9BA.proof_join {Q : FmlInD16 T Γ} {F : CAssnD16 T Γ} {v : Tm S .pure ξ.ctx (.base T.tid)}
    {r r' : CTm9BA T Γ ξ l .reg} (hr : CEqReg9BA E L r r' (Q.assn.star F)) :
    CEqReg9BA E L (.join v r) (.join v r') ((handleD16 v.lg Q).star F) :=
  CEqReg9BA.seqU hE hW1 (φ := Fx.none)
    (SafeRel.ValidReg.join (R := scPart T) (scPart_join hW1) (CValidReg9BA.retUnit _ _))
    (fun γ => (bind_retUnit9BA (Tree.thrOp (S := I.sig) (Fml := T.Fml) .join
      (T.tidN.nm (I.val v.lg γ))) γ (r.den γ)).symm)
    (fun γ => (bind_retUnit9BA (Tree.thrOp (S := I.sig) (Fml := T.Fml) .join
      (T.tidN.nm (I.val v.lg γ))) γ (r'.den γ)).symm) hr

theorem CEqReg9BA.proof_detach {Q : FmlInD16 T Γ} {F : CAssnD16 T Γ} {v : Tm S .pure ξ.ctx (.base T.tid)}
    {r r' : CTm9BA T Γ ξ l .reg} (he : ∀ γ, ∀ pq ∈ T.sem (Q.at γ), pq = emp)
    (hr : CEqReg9BA E L r r' F) : CEqReg9BA E L (.detach v r) (.detach v r') ((handleD16 v.lg Q).star F) :=
  CEqReg9BA.seqU hE hW1 (φ := Fx.none)
    (SafeRel.ValidReg.detach (R := scPart T) (scPart_detach hW1) he (CValidReg9BA.retUnit _ _))
    (fun γ => (bind_retUnit9BA (Tree.thrOp (S := I.sig) (Fml := T.Fml) .detach
      (T.tidN.nm (I.val v.lg γ))) γ (r.den γ)).symm)
    (fun γ => (bind_retUnit9BA (Tree.thrOp (S := I.sig) (Fml := T.Fml) .detach
      (T.tidN.nm (I.val v.lg γ))) γ (r'.den γ)).symm) hr

theorem CEqReg9BA.proof_newlock {R : FmlInD16 T Γ} {F : CAssnD16 T Γ} {r r' : CTm9BA T (.base T.lck :: Γ) ξ.c l .reg}
    (hR : ∀ γ, ((R.assn.star F).sat γ).Nonempty → Precise T.sem (R.at γ))
    (hr : CEqReg9BA E L.wk r r' ((lockAD16 1 one_pos (le_refl 1) (.var .z) R.wk).star F.wk)) :
    CEqReg9BA E L (.newlock R r) (.newlock R r') (R.assn.star F) :=
  CEqReg9BA.seq hE hW1 (φ := Fx.none) (r := r) (r' := r')
    (SafeRel.ValidReg.newlock (R := scPart T) (tot := False) (scPart_newlock hW1) hR
      (fun h => h.elim) (CValidReg9BA.retVar _ _))
    (fun γ => (bind_retVar9BA (Tree.thrOp (S := I.sig) (Fml := T.Fml) .newlock (R.at γ))
      (A := .base T.lck) T.lckN.of γ fun a => r.den (γ, a)).symm)
    (fun γ => (bind_retVar9BA (Tree.thrOp (S := I.sig) (Fml := T.Fml) .newlock (R.at γ))
      (A := .base T.lck) T.lckN.of γ fun a => r'.den (γ, a)).symm) hr

theorem CEqReg9BA.proof_acquire {R : FmlInD16 T Γ} {F : CAssnD16 T Γ} {v : Tm S .pure ξ.ctx (.base T.lck)}
    {r r' : CTm9BA T Γ ξ l .reg} {m : WithTop ℕ} {O : Finset ℕ} {x : ℚ} {hx : 0 < x} {hx' : x ≤ 1}
    (hr : CEqReg9BA E L r r' ((((obsAD16 T Γ m (insert R.lv O)).star R.assn).star
      (heldAD16 x hx hx' v.lg R)).star F)) :
    CEqReg9BA E L (.acquire v r) (.acquire v r')
        (((obsAD16 T Γ m O).star (lockAD16 x hx hx' v.lg R)).star F) :=
  CEqReg9BA.seqU hE hW1 (φ := Fx.none)
    (SafeRel.ValidReg.acquire (R := scPart T) (tot := False) (scPart_acquire hW1)
      (fun h => h.elim) (CValidReg9BA.retUnit _ _))
    (fun γ => (bind_retUnit9BA (Tree.thrOp (S := I.sig) (Fml := T.Fml) .acquire
      (T.lckN.nm (I.val v.lg γ))) γ (r.den γ)).symm)
    (fun γ => (bind_retUnit9BA (Tree.thrOp (S := I.sig) (Fml := T.Fml) .acquire
      (T.lckN.nm (I.val v.lg γ))) γ (r'.den γ)).symm) hr

theorem CEqReg9BA.proof_release {R : FmlInD16 T Γ} {F : CAssnD16 T Γ} {v : Tm S .pure ξ.ctx (.base T.lck)}
    {r r' : CTm9BA T Γ ξ l .reg} {m : WithTop ℕ} {O : Finset ℕ} {x : ℚ} {hx : 0 < x} {hx' : x ≤ 1}
    (hr : CEqReg9BA E L r r' (((obsAD16 T Γ m (O.erase R.lv)).star (lockAD16 x hx hx' v.lg R)).star F)) :
    CEqReg9BA E L (.release v r) (.release v r')
      ((((obsAD16 T Γ m O).star R.assn).star (heldAD16 x hx hx' v.lg R)).star F) :=
  CEqReg9BA.seqU hE hW1 (φ := Fx.none)
    (SafeRel.ValidReg.release (R := scPart T) (tot := False) (scPart_release hW1)
      (fun h => h.elim) (CValidReg9BA.retUnit _ _))
    (fun γ => (bind_retUnit9BA (Tree.thrOp (S := I.sig) (Fml := T.Fml) .release
      (T.lckN.nm (I.val v.lg γ))) γ (r.den γ)).symm)
    (fun γ => (bind_retUnit9BA (Tree.thrOp (S := I.sig) (Fml := T.Fml) .release
      (T.lckN.nm (I.val v.lg γ))) γ (r'.den γ)).symm) hr

theorem CEqReg9BA.proof_destroy {R : FmlInD16 T Γ} {F : CAssnD16 T Γ} {v : Tm S .pure ξ.ctx (.base T.lck)}
    {r r' : CTm9BA T Γ ξ l .reg} (hr : CEqReg9BA E L r r' (R.assn.star F)) :
    CEqReg9BA E L (.destroy v r) (.destroy v r') ((lockAD16 1 one_pos (le_refl 1) v.lg R).star F) :=
  CEqReg9BA.seqU hE hW1 (φ := Fx.none)
    (SafeRel.ValidReg.destroy (R := scPart T) (scPart_destroy hW1) (CValidReg9BA.retUnit _ _))
    (fun γ => (bind_retUnit9BA (Tree.thrOp (S := I.sig) (Fml := T.Fml) .destroy
      (T.lckN.nm (I.val v.lg γ))) γ (r.den γ)).symm)
    (fun γ => (bind_retUnit9BA (Tree.thrOp (S := I.sig) (Fml := T.Fml) .destroy
      (T.lckN.nm (I.val v.lg γ))) γ (r'.den γ)).symm) hr

theorem CEqReg9BA.proof_fork {P Q : FmlInD16 T Γ} {F : CAssnD16 T Γ} {φ : Fx}
    {c c' : CTm9BA T Γ ξ (.arr .unit) .reg} {r r' : CTm9BA T (.base T.tid :: Γ) ξ.c l .reg}
    (hP : ∀ γ, ((P.assn.star F).sat γ).Nonempty → Precise T.sem (P.at γ))
    (hc : CEqReg9BA E (.arr .unit ((obsAnyD16 T (.unit :: Γ)).star Q.wk.assn) φ) c c'
      (((obsAD16 T Γ Q.lv ∅).star P.assn).and (P.assn.star F).ceil))
    (hr : CEqReg9BA E L.wk r r' ((handleD16 (.var .z) Q.wk).star F.wk)) :
    CEqReg9BA E L (.fork P Q c r) (.fork P Q c' r') (P.assn.star F) := fun γ q hq D hD hqD => by
  have hne : ((P.assn.star F).sat γ).Nonempty := ⟨q, hq⟩
  have hn := SafeAtD16.names (L := L) hE hW1 (SafeRel.ValidReg.fork (R := scPart T) (scPart_fork hW1)
    hP hc.left hr.left γ q hq D hD hqD) hD hqD
  have hn' := SafeAtD16.names (L := L) hE hW1 (SafeRel.ValidReg.fork (R := scPart T)
    (scPart_fork hW1) hP hc.right hr.right γ q hq D hD hqD) hD hqD
  obtain ⟨q₁, f, ⟨hq₁, hn₁⟩, hf, hj⟩ := hq
  have hqD' := hqD
  rw [psuppD16 hW1 hj.1] at hqD'
  have hq₁D : supp (𝔸 := 𝔸) q₁.1 ⊆ D := Finset.union_subset_left hqD'
  have hfD : supp (𝔸 := 𝔸) f.1 ⊆ D := Finset.union_subset_right hqD'
  have hq2 : q.2 = f.2 := by
    have := hj.2
    rw [hn₁] at this
    exact join_func this (Obs.join_none_left f.2)
  -- the split of the part is the one of the typing
  have hsplit : ∀ pc pp : Part 𝔸 W T.Fml, pc ∈ T.sem (P.at γ) → Join pc pp q.1 →
      pc = q₁.1 ∧ pp = f.1 := fun pc pp hpc hjp => by
    have e1 : pc = q₁.1 := hP γ hne q.1 pc q₁.1 hpc hq₁ ⟨pp, join_comm hjp⟩ ⟨f.1, join_comm hj.1⟩
    subst e1
    exact ⟨rfl, join_cancel (join_comm hjp) (join_comm hj.1)⟩
  unfold RelAtD16
  rw [CTm9BA.den_fork] at hn hn'
  rw [CTm9BA.den_fork, CTm9BA.den_fork]
  refine E.fork (monotone_namesPostD16 _) monotone_const hqD hn hn'
    (fun a _ pc pp hpc hjp => ?_) (fun a _ pc pp pp' hpc hjp hpp => ?_)
  · -- the children
    obtain ⟨rfl, -⟩ := hsplit pc pp hpc hjp
    have h0 := hc γ (q₁.1, Obs.obs Q.lv ∅) ⟨⟨(emp, Obs.obs Q.lv ∅), (q₁.1, Obs.none),
      ⟨rfl, rfl⟩, ⟨hq₁, rfl⟩, join_obsD16 q₁.1 _⟩, hne⟩ (insert a D) (hD.trans (Finset.subset_insert a D))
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
      refine (Finset.subset_of_eq (supp_consD16 (A := .base T.tid) γ (T.tidN.of a))).trans ?_
      refine Finset.union_subset (hD.trans (Finset.subset_insert a D)) ((T.tidN.supp_of a).trans ?_)
      exact Finset.singleton_subset_iff.2 (Finset.mem_insert_self a D)
    have hppD : supp (𝔸 := 𝔸) pp' ⊆ insert a D := by
      rw [psuppD16 hW1 hpp, supp_hdl]
      exact Finset.union_subset (hfD.trans (Finset.subset_insert a D))
        (Finset.insert_subset_insert a ((Q.supp_at γ).trans hD))
    have hh : ((hdl W a (Q.at γ), Obs.none) : LPart 𝔸 W T.Fml) ∈
        (handleD16 (.var .z) Q.wk).sat ((γ, T.tidN.of a) : I.env (.base T.tid :: Γ)) := by
      refine ⟨?_, rfl⟩
      show hdl W a (Q.at γ) = hdl W (T.tidN.nm (I.val (.var .z)
        ((γ, T.tidN.of a) : I.env (.base T.tid :: Γ)))) (Q.at γ)
      rw [val_var_zD16, T.tidN.nm_of]
    have := hr (γ, T.tidN.of a) (pp', f.2)
      ⟨(hdl W a (Q.at γ), Obs.none), f, hh, hf, join_noneD16 (join_comm hpp) f.2⟩ (insert a D) hsub
      hppD
    unfold RelAtD16 at this
    rw [postD_wkD16] at this
    rw [hq2]
    exact this

end Ref

end SSA
