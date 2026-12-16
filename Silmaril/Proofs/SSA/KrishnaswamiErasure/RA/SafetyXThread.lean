module

public import Silmaril.SSA.KrishnaswamiErasure.RA.SafetyX.Thms
public import Silmaril.SSA.KrishnaswamiCAS.RA.Atomic.SafeNodes.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/SafetyXThread.lean
   Revision 38a3f6c3eb04c11840c4aebe570a09fdc1219ede. See docs/ssa/ssa-v2/krishnaswami-erasure.md. -/

public section

namespace SSA.Designated

open _root_.SSA.Ref

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W] {I : Interpretation 𝔸 𝒟 W} {Mem : Type} [NomSepAlg 𝔸 Mem]
  {T : ThrModel I 𝒩} {Er : RAV.Erasure 𝔸 W Mem} {MR : Machine 𝔸 (I.sig.withView 𝔸) Mem}
  {E : RAV.XFam 𝔸 I.sig Mem T.Fml}

section Rules

theorem proof_joinL_obs (p : Part 𝔸 W T.Fml) (o : Obs) :
    Join ((emp, o) : LPart 𝔸 W T.Fml) (p, Obs.none) (p, o) :=
  ⟨join_comm (join_emp p), Obs.join_none_right o⟩

theorem proof_joinL_none {p p' pp : Part 𝔸 W T.Fml} (h : Join p p' pp) (o : Obs) :
    Join ((p, Obs.none) : LPart 𝔸 W T.Fml) (p', o) (pp, o) :=
  ⟨h, Obs.join_none_left o⟩

theorem proof_rpsupp_erasure (Er : RAV.Erasure 𝔸 W Mem) {a b c : Part 𝔸 Mem T.Fml} (h : Join a b c) :
    supp (𝔸 := 𝔸) c = supp a ∪ supp b :=
  part_W1 Er.w1 _ _ _ h

theorem proof_supp_rcell_setHeld_erasure (ℓ : 𝔸) (cl : LCell T.Fml) (b : Bool) :
    supp (𝔸 := 𝔸) (cell Mem ℓ (cl.setHeld b)) = supp (cell Mem ℓ cl) := by
  rw [supp_cell, supp_cell]
  rfl

theorem Kn.proof_split_erasure {V : RA.View 𝔸} {D : Finset 𝔸} {r : Part 𝔸 Mem T.Fml} {h₁ h₂ : Part 𝔸 W T.Fml}
    (hc : Er.Cur V r.1) (hr : supp (𝔸 := 𝔸) r ⊆ D) (hj : Join h₁ h₂ (Er.eraseP r)) :
    ∃ r₁ r₂ : Part 𝔸 Mem T.Fml, Join r₁ r₂ r ∧ Er.eraseP r₁ = h₁ ∧ Er.eraseP r₂ = h₂ ∧
      Er.Cur V r₁.1 ∧ Er.Cur V r₂.1 ∧ supp (𝔸 := 𝔸) r₁ ⊆ D ∧ supp (𝔸 := 𝔸) r₂ ⊆ D := by
  obtain ⟨r₁, r₂, hjr, e1, e2⟩ := Er.eraseP_split hj
  obtain ⟨c1, c2⟩ := (Er.cur_join hjr.1).1 hc
  rw [proof_rpsupp_erasure Er hjr] at hr
  exact ⟨r₁, r₂, hjr, e1, e2, c1, c2, Finset.union_subset_left hr, Finset.union_subset_right hr⟩

theorem proof_xPart_fork : (xPart Er MR T E).Fork :=
  fun {Γ l Post P Q F φ γ c d} hP hc hr ρ hq D hD hs hK => by
  obtain ⟨V, q⟩ := ρ
  obtain ⟨hcur, hVD, hqD⟩ : Er.Cur V q.1.1 ∧ supp (𝔸 := 𝔸) V ⊆ D ∧ supp (𝔸 := 𝔸) q.1 ⊆ D := hK
  change ((Er.eraseP q.1, q.2) : LPart 𝔸 W T.Fml) ∈ _ at hq
  have hne : ((P.assn.star F).sat γ).Nonempty := ⟨_, hq⟩
  obtain ⟨q₁, f, ⟨hq₁, hn₁⟩, hf, hj⟩ := hq
  obtain ⟨r₁, r₂, hjr, e1, e2, c1, c2, hr₁D, hr₂D⟩ := Kn.proof_split_erasure hcur hqD hj.1
  have hq2 : q.2 = f.2 := by
    have : Join q₁.2 f.2 q.2 := hj.2
    rw [hn₁] at this
    exact join_func this (Obs.join_none_left f.2)
  show RSafeXP Er MR E Post D V _ q
  unfold RSafeXP
  refine RAV.rSafeX_fork hs hVD (Er.rPrecise_semUp_of T.sem (hP hne)) (pc := r₁) (pp := r₂)
    ⟨e1 ▸ hq₁, c1⟩ hjr fun a ha => ⟨?_, fun pp' hpp => ?_⟩
  · -- the child
    have h0 : RSafeXP Er MR E _ (insert a D) V c (r₁, Obs.obs Q.lv ∅) :=
      hc (V, (r₁, Obs.obs Q.lv ∅))
        (by
          show ((Er.eraseP r₁, Obs.obs Q.lv ∅) : LPart 𝔸 W T.Fml) ∈ _
          rw [e1]
          exact ⟨⟨(emp, Obs.obs Q.lv ∅), (q₁.1, Obs.none), ⟨rfl, rfl⟩, ⟨hq₁, rfl⟩,
            proof_joinL_obs q₁.1 _⟩, hne⟩)
        (insert a D) (hD.trans (Finset.subset_insert a D))
        ⟨c1, hVD.trans (Finset.subset_insert a D), hr₁D.trans (Finset.subset_insert a D)⟩
    have h1 : RAV.RSafeX MR (Er.semUp T.sem) E
        (Er.upQ fun _ => poolPost ((LTyR.arr .unit ((obsAny T (.unit :: Γ)).star Q.wk.assn) φ).at γ)
          (Obs.obs Q.lv ∅))
        (RAV.stopPost (Er.semUp T.sem) (Q.at γ)) (insert a D) V c r₁ :=
      RAV.RSafeX.conseq h0 (fun _ => subset_rfl) fun _ _ hy => hy.1.elim
    refine RAV.RSafeX.bind (sd := ∅) (fun π _ _ => Tree.smul_stopT π)
      (Finset.empty_subset _) h1 fun D' x V' p' _ _ hV' hm => ?_
    obtain ⟨⟨O', e, pq, ⟨he, -⟩, ⟨hpq, -⟩, hj'⟩, hcur'⟩ := hm
    have hp' : Er.eraseP p' = pq.1 := by
      have h2 : Join e.1 pq.1 (Er.eraseP p') := hj'.1
      rw [he] at h2
      exact join_func h2 (join_comm (join_emp pq.1))
    rw [Tree.stopT_eq]
    refine RAV.rSafeX_stop ?_ hV' ⟨?_, hcur'⟩
    · rw [← Tree.stopT_eq]
      exact Tree.supports_stopT _
    · show Er.eraseP p' ∈ T.sem (Q.at γ)
      rw [hp']
      exact hpq
  · -- the parent
    have hsub : supp (𝔸 := 𝔸) ((γ, T.tidN.of a) : I.env (.base T.tid :: Γ)) ⊆ insert a D := by
      refine (Finset.subset_of_eq (supp_cons (A := .base T.tid) γ (T.tidN.of a))).trans ?_
      refine Finset.union_subset (hD.trans (Finset.subset_insert a D)) ((T.tidN.supp_of a).trans ?_)
      exact Finset.singleton_subset_iff.2 (Finset.mem_insert_self a D)
    have hppD : supp (𝔸 := 𝔸) pp' ⊆ insert a D := by
      rw [proof_rpsupp_erasure Er hpp, supp_hdl]
      exact Finset.union_subset (hr₂D.trans (Finset.subset_insert a D))
        (Finset.insert_subset_insert a ((Q.supp_at γ).trans hD))
    have hh : ((hdl W a (Q.at γ), Obs.none) : LPart 𝔸 W T.Fml) ∈
        (handle (.var .z) Q.wk).sat ((γ, T.tidN.of a) : I.env (.base T.tid :: Γ)) := by
      refine ⟨?_, rfl⟩
      show hdl W a (Q.at γ) = hdl W (T.tidN.nm (I.val (.var .z)
        ((γ, T.tidN.of a) : I.env (.base T.tid :: Γ)))) (Q.at γ)
      rw [val_var_z, T.tidN.nm_of]
    have hpe : Join f.1 (hdl W a (Q.at γ)) (Er.eraseP pp') := by
      have := Er.eraseP_join hpp
      rwa [e2, Er.eraseP_hdl] at this
    have this : RSafeXP Er MR E Post (insert a D) V (d a) (pp', f.2) :=
      hr a (V, (pp', f.2))
        ⟨(hdl W a (Q.at γ), Obs.none), f, hh, hf, proof_joinL_none (join_comm hpe) f.2⟩ (insert a D) hsub
        ⟨(Er.cur_join hpp.1).2 ⟨c2, Er.cur_emp V⟩, hVD.trans (Finset.subset_insert a D), hppD⟩
    rw [hq2]
    exact this

/-- The names of a view and of a part that arrives at another view, with the names known. -/
private theorem kn_arrive {V Va : RA.View 𝔸} {D : Finset 𝔸} {r pq p' : Part 𝔸 Mem T.Fml}
    (c2 : Er.Cur V r.1) (hVD : supp (𝔸 := 𝔸) V ⊆ D) (hrD : supp (𝔸 := 𝔸) r ⊆ D)
    (hpq : Er.Cur Va pq.1) (hp' : Join r pq p') :
    Er.Cur (V ⊔ Va) p'.1 ∧ supp (𝔸 := 𝔸) (V ⊔ Va) ⊆ D ∪ supp pq ∪ supp Va ∧
      supp (𝔸 := 𝔸) p' ⊆ D ∪ supp pq ∪ supp Va := by
  refine ⟨(Er.cur_join hp'.1).2 ⟨Er.cur_mono c2 (RA.View.le_sup_left V Va),
    Er.cur_mono hpq (RA.View.le_sup_right V Va)⟩, ?_, ?_⟩
  · refine (RA.View.supp_sup_subset V Va).trans (Finset.union_subset ?_ Finset.subset_union_right)
    exact hVD.trans (Finset.subset_union_left.trans Finset.subset_union_left)
  · rw [proof_rpsupp_erasure Er hp']
    exact Finset.union_subset (hrD.trans (Finset.subset_union_left.trans Finset.subset_union_left))
      (Finset.subset_union_right.trans Finset.subset_union_left)

theorem proof_xPart_join : (xPart Er MR T E).Join :=
  fun {Γ l Post Q F v γ c} hr ρ hq D hD hs hK => by
  obtain ⟨V, q⟩ := ρ
  obtain ⟨hcur, hVD, hqD⟩ : Er.Cur V q.1.1 ∧ supp (𝔸 := 𝔸) V ⊆ D ∧ supp (𝔸 := 𝔸) q.1 ⊆ D := hK
  change ((Er.eraseP q.1, q.2) : LPart 𝔸 W T.Fml) ∈ _ at hq
  obtain ⟨q₁, f, ⟨hq₁, hn₁⟩, hf, hj⟩ := hq
  obtain ⟨r₁, r₂, hjr, e1, e2, c1, c2, hr₁D, hr₂D⟩ := Kn.proof_split_erasure hcur hqD hj.1
  have hq2 : q.2 = f.2 := by
    have : Join q₁.2 f.2 q.2 := hj.2
    rw [hn₁] at this
    exact join_func this (Obs.join_none_left f.2)
  have hj1 : Join r₂ (hdl Mem (T.tidN.nm (I.val v γ)) (Q.at γ)) q.1 := by
    have := hjr
    rw [Er.eq_hdl_of_eraseP (e1.trans hq₁)] at this
    exact join_comm this
  show RSafeXP Er MR E Post D V _ q
  unfold RSafeXP
  refine RAV.rSafeX_join hs hVD hj1 fun Va pq hpq p' hp' => ?_
  have hpe : Join f.1 (Er.eraseP pq) (Er.eraseP p') := by
    have := Er.eraseP_join hp'
    rwa [e2] at this
  have this : RSafeXP Er MR E Post (D ∪ supp pq ∪ supp Va) (V ⊔ Va) c (p', f.2) :=
    hr (V ⊔ Va, (p', f.2))
      ⟨(Er.eraseP pq, Obs.none), f, ⟨hpq.1, rfl⟩, hf, proof_joinL_none (join_comm hpe) f.2⟩
      (D ∪ supp pq ∪ supp Va) (hD.trans (Finset.subset_union_left.trans Finset.subset_union_left))
      (kn_arrive c2 hVD hr₂D hpq.2 hp')
  rw [hq2]
  exact this

theorem proof_xPart_detach : (xPart Er MR T E).Detach :=
  fun {Γ l Post Q F v γ c} he hr ρ hq D hD hs hK => by
  obtain ⟨V, q⟩ := ρ
  obtain ⟨hcur, hVD, hqD⟩ : Er.Cur V q.1.1 ∧ supp (𝔸 := 𝔸) V ⊆ D ∧ supp (𝔸 := 𝔸) q.1 ⊆ D := hK
  change ((Er.eraseP q.1, q.2) : LPart 𝔸 W T.Fml) ∈ _ at hq
  obtain ⟨q₁, f, ⟨hq₁, hn₁⟩, hf, hj⟩ := hq
  obtain ⟨r₁, r₂, hjr, e1, e2, c1, c2, hr₁D, hr₂D⟩ := Kn.proof_split_erasure hcur hqD hj.1
  have hq2 : q.2 = f.2 := by
    have : Join q₁.2 f.2 q.2 := hj.2
    rw [hn₁] at this
    exact join_func this (Obs.join_none_left f.2)
  have hj1 : Join r₂ (hdl Mem (T.tidN.nm (I.val v γ)) (Q.at γ)) q.1 := by
    have := hjr
    rw [Er.eq_hdl_of_eraseP (e1.trans hq₁)] at this
    exact join_comm this
  show RSafeXP Er MR E Post D V _ q
  unfold RSafeXP
  refine RAV.rSafeX_detach hs hVD hj1 (fun Va pq hpq => Er.eq_emp_of_eraseP (he _ hpq.1)) ?_
  have this : RSafeXP Er MR E Post D V c (r₂, f.2) :=
    hr (V, (r₂, f.2))
      (by
        show ((Er.eraseP r₂, f.2) : LPart 𝔸 W T.Fml) ∈ F.sat γ
        rw [e2]
        exact hf)
      D hD ⟨c2, hVD, hr₂D⟩
  rw [hq2]
  exact this

theorem proof_xPart_newlock {tot : Prop} : (xPart Er MR T E).Newlock tot :=
  fun {Γ l Post Rf F γ d} hR _ hr ρ hq D hD hs hK => by
  obtain ⟨V, q⟩ := ρ
  obtain ⟨hcur, hVD, hqD⟩ : Er.Cur V q.1.1 ∧ supp (𝔸 := 𝔸) V ⊆ D ∧ supp (𝔸 := 𝔸) q.1 ⊆ D := hK
  change ((Er.eraseP q.1, q.2) : LPart 𝔸 W T.Fml) ∈ _ at hq
  have hne : ((Rf.assn.star F).sat γ).Nonempty := ⟨_, hq⟩
  obtain ⟨q₁, f, ⟨hq₁, hn₁⟩, hf, hj⟩ := hq
  obtain ⟨r₁, r₂, hjr, e1, e2, c1, c2, hr₁D, hr₂D⟩ := Kn.proof_split_erasure hcur hqD hj.1
  have hq2 : q.2 = f.2 := by
    have : Join q₁.2 f.2 q.2 := hj.2
    rw [hn₁] at this
    exact join_func this (Obs.join_none_left f.2)
  show RSafeXP Er MR E Post D V _ q
  unfold RSafeXP
  refine RAV.rSafeX_newlock hs hVD (Er.rPrecise_semUp_of T.sem (hR hne)) (pR := r₁) (p₀ := r₂)
    ⟨e1 ▸ hq₁, c1⟩ hjr fun ℓ hl p' hp' => ?_
  have hsub : supp (𝔸 := 𝔸) ((γ, T.lckN.of ℓ) : I.env (.base T.lck :: Γ)) ⊆ insert ℓ D := by
    refine (Finset.subset_of_eq (supp_cons (A := .base T.lck) γ (T.lckN.of ℓ))).trans ?_
    refine Finset.union_subset (hD.trans (Finset.subset_insert ℓ D)) ((T.lckN.supp_of ℓ).trans ?_)
    exact Finset.singleton_subset_iff.2 (Finset.mem_insert_self ℓ D)
  have hp'D : supp (𝔸 := 𝔸) p' ⊆ insert ℓ D := by
    rw [proof_rpsupp_erasure Er hp', supp_cell]
    exact Finset.union_subset (hr₂D.trans (Finset.subset_insert ℓ D))
      (Finset.insert_subset_insert ℓ ((Rf.supp_at γ).trans hD))
  have hc : ((cell W ℓ (LCell.full false (Rf.at γ)), Obs.none) : LPart 𝔸 W T.Fml) ∈
      (lockA 1 one_pos (le_refl 1) (.var .z) Rf.wk).sat
        ((γ, T.lckN.of ℓ) : I.env (.base T.lck :: Γ)) := by
    refine ⟨?_, rfl, hR hne⟩
    show cell W ℓ (LCell.full false (Rf.at γ)) =
      cell W (T.lckN.nm (I.val (.var .z) ((γ, T.lckN.of ℓ) : I.env (.base T.lck :: Γ))))
        ⟨1, false, Rf.at γ, one_pos, le_refl 1⟩
    rw [val_var_z, T.lckN.nm_of]
    rfl
  have hpe : Join f.1 (cell W ℓ (LCell.full false (Rf.at γ))) (Er.eraseP p') := by
    have := Er.eraseP_join hp'
    rwa [e2, Er.eraseP_cell] at this
  have this : RSafeXP Er MR E Post (insert ℓ D) V (d ℓ) (p', f.2) :=
    hr ℓ (V, (p', f.2))
      ⟨(cell W ℓ (LCell.full false (Rf.at γ)), Obs.none), f, hc, hf,
        proof_joinL_none (join_comm hpe) f.2⟩
      (insert ℓ D) hsub
      ⟨(Er.cur_join hp'.1).2 ⟨c2, Er.cur_emp V⟩, hVD.trans (Finset.subset_insert ℓ D), hp'D⟩
  rw [hq2]
  exact this

theorem proof_xPart_acquire {tot : Prop} : (xPart Er MR T E).Acquire tot :=
  fun {Γ l Post Rf F v m O x hx hx' γ c} _ hr ρ hq D hD hs hK => by
    obtain ⟨V, q⟩ := ρ
    obtain ⟨hcur, hVD, hqD⟩ : Er.Cur V q.1.1 ∧ supp (𝔸 := 𝔸) V ⊆ D ∧ supp (𝔸 := 𝔸) q.1 ⊆ D := hK
    change ((Er.eraseP q.1, q.2) : LPart 𝔸 W T.Fml) ∈ _ at hq
    obtain ⟨q₁, f, ⟨qo, qc, ⟨ho1, ho2⟩, ⟨hc1, hc2, hc3⟩, hj₀⟩, hf, hj⟩ := hq
    -- the part of the obligation token and of the cell
    have h11 : q₁.1 = cellAt x hx hx' false v Rf γ := by
      have := hj₀.1
      rw [ho1, hc1] at this
      exact join_func this (join_comm (join_emp _))
    have h12 : q₁.2 = Obs.obs m O := by
      have := hj₀.2
      rw [ho2, hc2] at this
      exact join_func this (Obs.join_none_right _)
    have hjo : Join q₁.2 f.2 q.2 := hj.2
    have hf2 : f.2 = Obs.none := by
      have := hjo
      rw [h12] at this
      rcases Obs.join_iff.1 this with ⟨h, -⟩ | ⟨h, -⟩
      · exact (Obs.noConfusion h)
      · exact h
    have hq2 : q.2 = Obs.obs m O := by
      have := hjo
      rw [h12, hf2] at this
      exact join_func this (Obs.join_none_right _)
    obtain ⟨r₁, r₂, hjr, e1, e2, c1, c2, hr₁D, hr₂D⟩ := Kn.proof_split_erasure hcur hqD hj.1
    have er₁ : r₁ = cell Mem (T.lckN.nm (I.val v γ)) ⟨x, false, Rf.at γ, hx, hx'⟩ :=
      Er.eq_cell_of_eraseP (e1.trans h11)
    have hj1 : Join r₂ (cell Mem (T.lckN.nm (I.val v γ)) ⟨x, false, Rf.at γ, hx, hx'⟩) q.1 := by
      have := hjr
      rw [er₁] at this
      exact join_comm this
    rw [er₁] at hr₁D
    show RSafeXP Er MR E Post D V _ q
    unfold RSafeXP
    refine RAV.rSafeX_acquire hs hVD (cl := ⟨x, false, Rf.at γ, hx, hx'⟩) rfl hj1
      fun Vl pR hpR p₁ p' h1 h2 => ?_
    have hp₁D : supp (𝔸 := 𝔸) p₁ ⊆ D := by
      rw [proof_rpsupp_erasure Er h1, proof_supp_rcell_setHeld_erasure]
      exact Finset.union_subset hr₂D hr₁D
    have hc₁ : Er.Cur V p₁.1 := (Er.cur_join h1.1).2 ⟨c2, Er.cur_emp V⟩
    have h1e : Join f.1 (cellAt x hx hx' true v Rf γ) (Er.eraseP p₁) := by
      have := Er.eraseP_join h1
      rwa [e2, Er.eraseP_cell] at this
    have h2e : Join (Er.eraseP p₁) (Er.eraseP pR) (Er.eraseP p') := Er.eraseP_join h2
    obtain ⟨bc, h3, h4⟩ := join_assoc h1e h2e
    -- `p'` is the part of the lock, the held cell and the frame
    have hmem : ((Er.eraseP p', Obs.obs m (insert Rf.lv O)) : LPart 𝔸 W T.Fml) ∈
        ((((obsA T Γ m (insert Rf.lv O)).star Rf.assn).star (heldA x hx hx' v Rf)).star F).sat γ :=
        by
      refine ⟨(bc, Obs.obs m (insert Rf.lv O)), f, ⟨(Er.eraseP pR, Obs.obs m (insert Rf.lv O)),
        (cellAt x hx hx' true v Rf γ, Obs.none),
        ⟨(emp, Obs.obs m (insert Rf.lv O)), (Er.eraseP pR, Obs.none),
          ⟨rfl, rfl⟩, ⟨hpR.1, rfl⟩, proof_joinL_obs (Er.eraseP pR) _⟩, ⟨rfl, rfl, hc3⟩, ?_⟩, hf, ?_⟩
      · exact ⟨join_comm h3, Obs.join_none_right _⟩
      · refine ⟨join_comm h4, ?_⟩
        show Join (Obs.obs m (insert Rf.lv O)) f.2 (Obs.obs m (insert Rf.lv O))
        rw [hf2]
        exact Obs.join_none_right _
    have this : RSafeXP Er MR E Post (D ∪ supp pR ∪ supp Vl) (V ⊔ Vl) c
        (p', Obs.obs m (insert Rf.lv O)) :=
      hr (V ⊔ Vl, (p', Obs.obs m (insert Rf.lv O))) hmem (D ∪ supp pR ∪ supp Vl)
        (hD.trans (Finset.subset_union_left.trans Finset.subset_union_left))
        (kn_arrive hc₁ hVD hp₁D hpR.2 h2)
    rw [hq2, ← poolPost_set Post (Obs.obs m O) (insert Rf.lv O)]
    exact this

theorem proof_xPart_release {tot : Prop} : (xPart Er MR T E).Release tot :=
  fun {Γ l Post Rf F v m O x hx hx' γ c} _ hr ρ hq D hD hs hK => by
    obtain ⟨V, q⟩ := ρ
    obtain ⟨hcur, hVD, hqD⟩ : Er.Cur V q.1.1 ∧ supp (𝔸 := 𝔸) V ⊆ D ∧ supp (𝔸 := 𝔸) q.1 ⊆ D := hK
    change ((Er.eraseP q.1, q.2) : LPart 𝔸 W T.Fml) ∈ _ at hq
    obtain ⟨q₁, f, ⟨q₂, qc, ⟨qo, qR, ⟨ho1, ho2⟩, ⟨hR1, hR2⟩, hj₀⟩, ⟨hc1, hc2, hc3⟩, hj₁⟩, hf, hj⟩ :=
      hq
    have h21 : q₂.1 = qR.1 := by
      have := hj₀.1
      rw [ho1] at this
      exact join_func this (join_comm (join_emp _))
    have h22 : q₂.2 = Obs.obs m O := by
      have := hj₀.2
      rw [ho2, hR2] at this
      exact join_func this (Obs.join_none_right _)
    have h12 : q₁.2 = Obs.obs m O := by
      have := hj₁.2
      rw [h22, hc2] at this
      exact join_func this (Obs.join_none_right _)
    have hjo : Join q₁.2 f.2 q.2 := hj.2
    have hf2 : f.2 = Obs.none := by
      have := hjo
      rw [h12] at this
      rcases Obs.join_iff.1 this with ⟨h, -⟩ | ⟨h, -⟩
      · exact (Obs.noConfusion h)
      · exact h
    have hq2 : q.2 = Obs.obs m O := by
      have := hjo
      rw [h12, hf2] at this
      exact join_func this (Obs.join_none_right _)
    -- the erasure of `q.1` is the part of the lock, the frame, and the held cell
    have hjR : Join qR.1 (cellAt x hx hx' true v Rf γ) q₁.1 := by
      have := hj₁.1
      rwa [h21, hc1] at this
    obtain ⟨p₀, h5, h6⟩ : ∃ p₀, Join qR.1 f.1 p₀ ∧
        Join p₀ (cellAt x hx hx' true v Rf γ) (Er.eraseP q.1) := by
      obtain ⟨cf, h1, h2⟩ := join_assoc hjR hj.1
      obtain ⟨p₀, h3, h4⟩ := join_assoc' h2 (join_comm h1)
      exact ⟨p₀, h3, h4⟩
    -- the RA part over it
    obtain ⟨s₀, sc, hjs, es₀, esc, cs₀, -, hs₀D, hscD⟩ := Kn.proof_split_erasure hcur hqD h6
    have hsc : sc = cell Mem (T.lckN.nm (I.val v γ)) ⟨x, true, Rf.at γ, hx, hx'⟩ :=
      Er.eq_cell_of_eraseP esc
    rw [hsc] at hjs hscD
    obtain ⟨sR, sf, hjf, eR, ef, cR, cf, -, hsfD⟩ :=
      Kn.proof_split_erasure (Er := Er) cs₀ hs₀D (es₀.symm ▸ h5)
    show RSafeXP Er MR E Post D V _ q
    unfold RSafeXP
    refine RAV.rSafeX_release hs hVD (cl := ⟨x, true, Rf.at γ, hx, hx'⟩) rfl
      (Er.rPrecise_semUp_of T.sem hc3) hjs ⟨eR ▸ hR1, cR⟩ hjf fun p' hp' => ?_
    have hp'D : supp (𝔸 := 𝔸) p' ⊆ D := by
      rw [proof_rpsupp_erasure Er hp', proof_supp_rcell_setHeld_erasure]
      exact Finset.union_subset hsfD hscD
    have hpe : Join f.1 (cellAt x hx hx' false v Rf γ) (Er.eraseP p') := by
      have := Er.eraseP_join hp'
      rwa [ef, Er.eraseP_cell] at this
    have hmem : ((Er.eraseP p', Obs.obs m (O.erase Rf.lv)) : LPart 𝔸 W T.Fml) ∈
        (((obsA T Γ m (O.erase Rf.lv)).star (lockA x hx hx' v Rf)).star F).sat γ := by
      refine ⟨(cellAt x hx hx' false v Rf γ, Obs.obs m (O.erase Rf.lv)), f,
        ⟨(emp, Obs.obs m (O.erase Rf.lv)), (cellAt x hx hx' false v Rf γ, Obs.none), ⟨rfl, rfl⟩,
          ⟨rfl, rfl, hc3⟩, proof_joinL_obs _ _⟩, hf, join_comm hpe, ?_⟩
      show Join (Obs.obs m (O.erase Rf.lv)) f.2 (Obs.obs m (O.erase Rf.lv))
      rw [hf2]
      exact Obs.join_none_right _
    have this : RSafeXP Er MR E Post D V c (p', Obs.obs m (O.erase Rf.lv)) :=
      hr (V, (p', Obs.obs m (O.erase Rf.lv))) hmem D hD
        ⟨(Er.cur_join hp'.1).2 ⟨cf, Er.cur_emp V⟩, hVD, hp'D⟩
    rw [hq2, ← poolPost_set Post (Obs.obs m O) (O.erase Rf.lv)]
    exact this

theorem proof_xPart_destroy : (xPart Er MR T E).Destroy :=
  fun {Γ l Post Rf F v γ c} hr ρ hq D hD hs hK => by
    obtain ⟨V, q⟩ := ρ
    obtain ⟨hcur, hVD, hqD⟩ : Er.Cur V q.1.1 ∧ supp (𝔸 := 𝔸) V ⊆ D ∧ supp (𝔸 := 𝔸) q.1 ⊆ D := hK
    change ((Er.eraseP q.1, q.2) : LPart 𝔸 W T.Fml) ∈ _ at hq
    obtain ⟨q₁, f, ⟨hq₁, hn₁, -⟩, hf, hj⟩ := hq
    obtain ⟨r₁, r₂, hjr, e1, e2, c1, c2, hr₁D, hr₂D⟩ := Kn.proof_split_erasure hcur hqD hj.1
    have hq2 : q.2 = f.2 := by
      have : Join q₁.2 f.2 q.2 := hj.2
      rw [hn₁] at this
      exact join_func this (Obs.join_none_left f.2)
    have hj1 : Join r₂ (cell Mem (T.lckN.nm (I.val v γ)) (LCell.full false (Rf.at γ))) q.1 := by
      have := hjr
      rw [Er.eq_cell_of_eraseP (e1.trans hq₁)] at this
      exact join_comm this
    show RSafeXP Er MR E Post D V _ q
    unfold RSafeXP
    refine RAV.rSafeX_destroy hs hVD hj1 fun Vl pR hpR p' hp' => ?_
    have hpe : Join f.1 (Er.eraseP pR) (Er.eraseP p') := by
      have := Er.eraseP_join hp'
      rwa [e2] at this
    have this : RSafeXP Er MR E Post (D ∪ supp pR ∪ supp Vl) (V ⊔ Vl) c (p', f.2) :=
      hr (V ⊔ Vl, (p', f.2))
        ⟨(Er.eraseP pR, Obs.none), f, ⟨hpR.1, rfl⟩, hf, proof_joinL_none (join_comm hpe) f.2⟩
        (D ∪ supp pR ∪ supp Vl)
        (hD.trans (Finset.subset_union_left.trans Finset.subset_union_left))
        (kn_arrive c2 hVD hr₂D hpR.2 hp')
    rw [hq2]
    exact this

end Rules

end Ref

end SSA.Designated
