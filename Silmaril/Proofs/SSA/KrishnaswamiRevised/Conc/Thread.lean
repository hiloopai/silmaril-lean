module

public import Silmaril.SSA.Krishnaswami.Conc.Thread.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Conc.Valid.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/Thread.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {Γ : Ctx S}

section Rules

variable {l : S.LTy} {L : LTyR T.parts Γ l}

variable (hW1 : NomSepAlg.W1 𝔸 W)

include hW1

theorem CValidRegRev.proof_fork {P Q : FmlIn T Γ} {F : CAssn T Γ} {φ : Fx}
    {c : CTm T Γ (.arr .unit) .reg} {r : CTm T (.base T.tid :: Γ) l .reg}
    (hP : ∀ γ, Precise T.sem (P.at γ))
    (hc : CValidRegRev (.arr .unit ((obsAny T (.unit :: Γ)).star Q.wk.assn) φ) c
      ((obsA T Γ Q.lv ∅).star P.assn))
    (hr : CValidRegRev L.wk r ((handle (.var .z) Q.wk).star F.wk)) :
    CValidRegRev L (.fork P Q c r) (P.assn.star F) := fun γ q hq D hD hqD => by
  obtain ⟨q₁, f, ⟨hq₁, hn₁⟩, hf, hj⟩ := hq
  rw [psupp hW1 hj.1] at hqD
  have hq₁D : supp (𝔸 := 𝔸) q₁.1 ⊆ D := Finset.union_subset_left hqD
  have hfD : supp (𝔸 := 𝔸) f.1 ⊆ D := Finset.union_subset_right hqD
  have hq2 : q.2 = f.2 := by
    have := hj.2
    rw [hn₁] at this
    exact join_func this (Obs.join_none_left f.2)
  have hs := supports_mono hD ((CTm.fork P Q c r).supports_den γ)
  unfold SafeAtRev
  rw [CTm.den_fork] at hs ⊢
  refine Machine.safeD_forkRev hs (hP γ) hq₁ hj.1 fun a ha => ⟨?_, fun pp' hpp => ?_⟩
  · -- the child
    have h0 := hc γ (q₁.1, Obs.obs Q.lv ∅) ⟨(emp, Obs.obs Q.lv ∅), (q₁.1, Obs.none),
      ⟨rfl, rfl⟩, ⟨hq₁, rfl⟩, join_obs q₁.1 _⟩ (insert a D) (hD.trans (Finset.subset_insert a D))
      (hq₁D.trans (Finset.subset_insert a D))
    have h1 : I.Mt.SafeDRev T.sem
        (fun _ => postD (LTyR.arr .unit ((obsAny T (.unit :: Γ)).star Q.wk.assn) φ) γ
          (Obs.obs Q.lv ∅))
        (fun _ => T.sem (Q.at γ)) (insert a D) (c.den γ) q₁.1 :=
      Machine.SafeDRev.conseq h0 (fun _ => subset_rfl) fun _ _ hy => hy.elim
    refine Machine.SafeDRev.bind (sd := ∅) (fun π _ _ => Tree.smul_stopT π)
      (Finset.empty_subset _) h1 fun D' x p' _ _ hm => ?_
    obtain ⟨O', e, pq, ⟨he, -⟩, ⟨hpq, -⟩, hj'⟩ := hm
    have hp' : p' = pq.1 := by
      have h2 : Join e.1 pq.1 p' := hj'.1
      rw [he] at h2
      exact join_func h2 (join_comm (join_emp pq.1))
    rw [Tree.stopT_eq]
    refine Machine.safeD_stopRev ?_ ?_
    · rw [← Tree.stopT_eq]
      exact Tree.supports_stopT _
    · rw [hp']
      exact hpq
  · -- the parent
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
    unfold SafeAtRev at this
    rw [postD_wk] at this
    rw [hq2]
    exact this

theorem CValidRegRev.proof_join {Q : FmlIn T Γ} {F : CAssn T Γ} {v : Tm S .pure Γ (.base T.tid)}
    {r : CTm T Γ l .reg} (hr : CValidRegRev L r (Q.assn.star F)) :
    CValidRegRev L (.join v r) ((handle v Q).star F) := fun γ q hq D hD hqD => by
  obtain ⟨q₁, f, ⟨hq₁, hn₁⟩, hf, hj⟩ := hq
  rw [psupp hW1 hj.1] at hqD
  have hfD : supp (𝔸 := 𝔸) f.1 ⊆ D := Finset.union_subset_right hqD
  have hq2 : q.2 = f.2 := by
    have := hj.2
    rw [hn₁] at this
    exact join_func this (Obs.join_none_left f.2)
  have hs := supports_mono hD ((CTm.join v r).supports_den γ)
  have hj1 : Join f.1 (hdl W (T.tidN.nm (I.val v γ)) (Q.at γ)) q.1 := by
    have := hj.1
    rw [hq₁] at this
    exact join_comm this
  unfold SafeAtRev
  rw [CTm.den_join] at hs ⊢
  refine Machine.safeD_joinRev hs hj1 fun pq hpq p' hp' => ?_
  have := hr γ (p', f.2) ⟨(pq, Obs.none), f, ⟨hpq, rfl⟩, hf, join_none (join_comm hp') f.2⟩
    (D ∪ supp pq) (hD.trans Finset.subset_union_left)
    (by rw [psupp hW1 hp']; exact Finset.union_subset_union_left hfD)
  unfold SafeAtRev at this
  rw [hq2]
  exact this

theorem CValidRegRev.proof_detach {Q : FmlIn T Γ} {F : CAssn T Γ} {v : Tm S .pure Γ (.base T.tid)}
    {r : CTm T Γ l .reg} (he : ∀ γ, ∀ pq ∈ T.sem (Q.at γ), pq = emp) (hr : CValidRegRev L r F) :
    CValidRegRev L (.detach v r) ((handle v Q).star F) := fun γ q hq D hD hqD => by
  obtain ⟨q₁, f, ⟨hq₁, hn₁⟩, hf, hj⟩ := hq
  rw [psupp hW1 hj.1] at hqD
  have hfD : supp (𝔸 := 𝔸) f.1 ⊆ D := Finset.union_subset_right hqD
  have hq2 : q.2 = f.2 := by
    have := hj.2
    rw [hn₁] at this
    exact join_func this (Obs.join_none_left f.2)
  have hs := supports_mono hD ((CTm.detach v r).supports_den γ)
  have hj1 : Join f.1 (hdl W (T.tidN.nm (I.val v γ)) (Q.at γ)) q.1 := by
    have := hj.1
    rw [hq₁] at this
    exact join_comm this
  unfold SafeAtRev
  rw [CTm.den_detach] at hs ⊢
  refine Machine.safeD_detachRev hs hj1 (he γ) ?_
  have := hr γ f hf D hD hfD
  unfold SafeAtRev at this
  rw [hq2]
  exact this

theorem CValidRegRev.proof_newlock {R : FmlIn T Γ} {F : CAssn T Γ} {r : CTm T (.base T.lck :: Γ) l .reg}
    (hR : ∀ γ, Precise T.sem (R.at γ))
    (hr : CValidRegRev L.wk r ((lockARev 1 one_pos (le_refl 1) (.var .z) R.wk).star F.wk)) :
    CValidRegRev L (.newlock R r) (R.assn.star F) := fun γ q hq D hD hqD => by
  obtain ⟨q₁, f, ⟨hq₁, hn₁⟩, hf, hj⟩ := hq
  rw [psupp hW1 hj.1] at hqD
  have hfD : supp (𝔸 := 𝔸) f.1 ⊆ D := Finset.union_subset_right hqD
  have hq2 : q.2 = f.2 := by
    have := hj.2
    rw [hn₁] at this
    exact join_func this (Obs.join_none_left f.2)
  have hs := supports_mono hD ((CTm.newlock R r).supports_den γ)
  unfold SafeAtRev
  rw [CTm.den_newlock] at hs ⊢
  refine Machine.safeD_newlockRev hs (hR γ) hq₁ hj.1 fun ℓ hl p' hp' => ?_
  have hsub : supp (𝔸 := 𝔸) ((γ, T.lckN.of ℓ) : I.env (.base T.lck :: Γ)) ⊆ insert ℓ D := by
    refine (Finset.subset_of_eq (supp_cons (A := .base T.lck) γ (T.lckN.of ℓ))).trans ?_
    refine Finset.union_subset (hD.trans (Finset.subset_insert ℓ D)) ((T.lckN.supp_of ℓ).trans ?_)
    exact Finset.singleton_subset_iff.2 (Finset.mem_insert_self ℓ D)
  have hp'D : supp (𝔸 := 𝔸) p' ⊆ insert ℓ D := by
    rw [psupp hW1 hp', supp_cell]
    exact Finset.union_subset (hfD.trans (Finset.subset_insert ℓ D))
      (Finset.insert_subset_insert ℓ ((R.supp_at γ).trans hD))
  have hc : ((cell W ℓ (LCell.full false (R.at γ)), Obs.none) : LPart 𝔸 W T.Fml) ∈
      (lockARev 1 one_pos (le_refl 1) (.var .z) R.wk).sat
        ((γ, T.lckN.of ℓ) : I.env (.base T.lck :: Γ)) := by
    refine ⟨?_, rfl, hR γ⟩
    show cell W ℓ (LCell.full false (R.at γ)) =
      cell W (T.lckN.nm (I.val (.var .z) ((γ, T.lckN.of ℓ) : I.env (.base T.lck :: Γ))))
        ⟨1, false, R.at γ, one_pos, le_refl 1⟩
    rw [val_var_z, T.lckN.nm_of]
    rfl
  have := hr (γ, T.lckN.of ℓ) (p', f.2)
    ⟨(cell W ℓ (LCell.full false (R.at γ)), Obs.none), f, hc, hf, join_none (join_comm hp') f.2⟩
    (insert ℓ D) hsub hp'D
  unfold SafeAtRev at this
  rw [postD_wk] at this
  rw [hq2]
  exact this

theorem CValidRegRev.proof_acquire {R : FmlIn T Γ} {F : CAssn T Γ} {v : Tm S .pure Γ (.base T.lck)}
    {r : CTm T Γ l .reg} {m : WithTop ℕ} {O : Finset ℕ} {x : ℚ} {hx : 0 < x} {hx' : x ≤ 1}
    (hr : CValidRegRev L r ((((obsA T Γ m (insert R.lv O)).star R.assn).star
      (heldARev x hx hx' v R)).star F)) :
    CValidRegRev L (.acquire v r) (((obsA T Γ m O).star (lockARev x hx hx' v R)).star F) :=
  fun γ q hq D hD hqD => by
    obtain ⟨q₁, f, ⟨qo, qc, ⟨ho1, ho2⟩, ⟨hc1, hc2, hc3⟩, hj₀⟩, hf, hj⟩ := hq
    -- the part of the obligation token and of the cell
    have h11 : q₁.1 = cellAt x hx hx' false v R γ := by
      have := hj₀.1
      rw [ho1, hc1] at this
      exact join_func this (join_comm (join_emp _))
    have h12 : q₁.2 = Obs.obs m O := by
      have := hj₀.2
      rw [ho2, hc2] at this
      exact join_func this (Obs.join_none_right _)
    have hf2 : f.2 = Obs.none := by
      have := hj.2
      rw [h12] at this
      rcases Obs.join_iff.1 this with ⟨h, -⟩ | ⟨h, -⟩
      · exact (Obs.noConfusion h)
      · exact h
    have hq2 : q.2 = Obs.obs m O := by
      have := hj.2
      rw [h12, hf2] at this
      exact join_func this (Obs.join_none_right _)
    have hs := supports_mono hD ((CTm.acquire v r).supports_den γ)
    have hj1 : Join f.1 (cell W (T.lckN.nm (I.val v γ)) ⟨x, false, R.at γ, hx, hx'⟩) q.1 := by
      have := hj.1
      rw [h11] at this
      exact join_comm this
    rw [psupp hW1 hj1] at hqD
    unfold SafeAtRev
    rw [CTm.den_acquire] at hs ⊢
    refine Machine.safeD_acquireRev hs (cl := ⟨x, false, R.at γ, hx, hx'⟩) rfl hj1
      fun pR hpR p₁ p' h1 h2 => ?_
    have hp'D : supp (𝔸 := 𝔸) p' ⊆ D ∪ supp pR := by
      rw [psupp hW1 h2, psupp hW1 h1, supp_cell_setHeld]
      exact Finset.union_subset_union_left hqD
    obtain ⟨bc, h3, h4⟩ := join_assoc h1 h2
    -- `p'` is the part of the lock, the held cell and the frame
    have hmem : ((p', Obs.obs m (insert R.lv O)) : LPart 𝔸 W T.Fml) ∈
        ((((obsA T Γ m (insert R.lv O)).star R.assn).star (heldARev x hx hx' v R)).star F).sat γ := by
      refine ⟨(bc, Obs.obs m (insert R.lv O)), f, ⟨(pR, Obs.obs m (insert R.lv O)),
        (cellAt x hx hx' true v R γ, Obs.none), ⟨(emp, Obs.obs m (insert R.lv O)), (pR, Obs.none),
          ⟨rfl, rfl⟩, ⟨hpR, rfl⟩, join_obs pR _⟩, ⟨rfl, rfl, hc3⟩, ?_⟩, hf, ?_⟩
      · exact ⟨join_comm h3, Obs.join_none_right _⟩
      · refine ⟨join_comm h4, ?_⟩
        show Join (Obs.obs m (insert R.lv O)) f.2 (Obs.obs m (insert R.lv O))
        rw [hf2]
        exact Obs.join_none_right _
    have := hr γ (p', Obs.obs m (insert R.lv O)) hmem (D ∪ supp pR)
      (hD.trans Finset.subset_union_left) hp'D
    unfold SafeAtRev at this
    rw [hq2, ← postD_set L γ (Obs.obs m O) (insert R.lv O)]
    exact this

theorem CValidRegRev.proof_release {R : FmlIn T Γ} {F : CAssn T Γ} {v : Tm S .pure Γ (.base T.lck)}
    {r : CTm T Γ l .reg} {m : WithTop ℕ} {O : Finset ℕ} {x : ℚ} {hx : 0 < x} {hx' : x ≤ 1}
    (hr : CValidRegRev L r (((obsA T Γ m (O.erase R.lv)).star (lockARev x hx hx' v R)).star F)) :
    CValidRegRev L (.release v r)
      ((((obsA T Γ m O).star R.assn).star (heldARev x hx hx' v R)).star F) :=
  fun γ q hq D hD hqD => by
    obtain ⟨q₁, f, ⟨q₂, qc, ⟨qo, qR, ⟨ho1, ho2⟩, ⟨hR1, hR2⟩, hj₀⟩, ⟨hc1, hc2, hc3⟩, hj₁⟩, hf, hj⟩ := hq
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
    have hf2 : f.2 = Obs.none := by
      have := hj.2
      rw [h12] at this
      rcases Obs.join_iff.1 this with ⟨h, -⟩ | ⟨h, -⟩
      · exact (Obs.noConfusion h)
      · exact h
    have hq2 : q.2 = Obs.obs m O := by
      have := hj.2
      rw [h12, hf2] at this
      exact join_func this (Obs.join_none_right _)
    -- `q.1` is the part of the lock, the frame, and the held cell
    have hjR : Join qR.1 (cellAt x hx hx' true v R γ) q₁.1 := by
      have := hj₁.1
      rwa [h21, hc1] at this
    obtain ⟨p₀, h5, h6⟩ : ∃ p₀, Join qR.1 f.1 p₀ ∧
        Join p₀ (cellAt x hx hx' true v R γ) q.1 := by
      obtain ⟨cf, h1, h2⟩ := join_assoc hjR hj.1
      obtain ⟨p₀, h3, h4⟩ := join_assoc' h2 (join_comm h1)
      exact ⟨p₀, h3, h4⟩
    have hs := supports_mono hD ((CTm.release v r).supports_den γ)
    unfold SafeAtRev
    rw [CTm.den_release] at hs ⊢
    refine Machine.safeD_releaseRev hs (cl := ⟨x, true, R.at γ, hx, hx'⟩) rfl hc3 h6 hR1 h5
      fun p' hp' => ?_
    have hp'D : supp (𝔸 := 𝔸) p' ⊆ D := by
      have e1 : supp (𝔸 := 𝔸) q.1 = supp p₀ ∪ supp (cell W (T.lckN.nm (I.val v γ))
          (⟨x, true, R.at γ, hx, hx'⟩ : LCell T.Fml)) := psupp hW1 h6
      rw [e1, psupp hW1 h5] at hqD
      rw [psupp hW1 hp', supp_cell_setHeld]
      exact Finset.union_subset
        ((Finset.subset_union_right.trans Finset.subset_union_left).trans hqD)
        (Finset.subset_union_right.trans hqD)
    have hmem : ((p', Obs.obs m (O.erase R.lv)) : LPart 𝔸 W T.Fml) ∈
        (((obsA T Γ m (O.erase R.lv)).star (lockARev x hx hx' v R)).star F).sat γ := by
      refine ⟨(cellAt x hx hx' false v R γ, Obs.obs m (O.erase R.lv)), f,
        ⟨(emp, Obs.obs m (O.erase R.lv)), (cellAt x hx hx' false v R γ, Obs.none), ⟨rfl, rfl⟩,
          ⟨rfl, rfl, hc3⟩, join_obs _ _⟩, hf, join_comm hp', ?_⟩
      show Join (Obs.obs m (O.erase R.lv)) f.2 (Obs.obs m (O.erase R.lv))
      rw [hf2]
      exact Obs.join_none_right _
    have := hr γ (p', Obs.obs m (O.erase R.lv)) hmem D hD hp'D
    unfold SafeAtRev at this
    rw [hq2, ← postD_set L γ (Obs.obs m O) (O.erase R.lv)]
    exact this

theorem CValidRegRev.proof_destroy {R : FmlIn T Γ} {F : CAssn T Γ} {v : Tm S .pure Γ (.base T.lck)}
    {r : CTm T Γ l .reg} (hr : CValidRegRev L r (R.assn.star F)) :
    CValidRegRev L (.destroy v r) ((lockARev 1 one_pos (le_refl 1) v R).star F) :=
  fun γ q hq D hD hqD => by
    obtain ⟨q₁, f, ⟨hq₁, hn₁, -⟩, hf, hj⟩ := hq
    rw [psupp hW1 hj.1] at hqD
    have hfD : supp (𝔸 := 𝔸) f.1 ⊆ D := Finset.union_subset_right hqD
    have hq2 : q.2 = f.2 := by
      have := hj.2
      rw [hn₁] at this
      exact join_func this (Obs.join_none_left f.2)
    have hs := supports_mono hD ((CTm.destroy v r).supports_den γ)
    have hj1 : Join f.1 (cell W (T.lckN.nm (I.val v γ)) (LCell.full false (R.at γ))) q.1 := by
      have := hj.1
      rw [hq₁] at this
      exact join_comm this
    unfold SafeAtRev
    rw [CTm.den_destroy] at hs ⊢
    refine Machine.safeD_destroyRev hs hj1 fun pR hpR p' hp' => ?_
    have := hr γ (p', f.2) ⟨(pR, Obs.none), f, ⟨hpR, rfl⟩, hf, join_none (join_comm hp') f.2⟩
      (D ∪ supp pR) (hD.trans Finset.subset_union_left)
      (by rw [psupp hW1 hp']; exact Finset.union_subset_union_left hfD)
    unfold SafeAtRev at this
    rw [hq2]
    exact this

end Rules

end Ref

end SSA
