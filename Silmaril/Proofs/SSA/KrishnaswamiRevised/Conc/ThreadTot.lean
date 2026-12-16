module

public import Silmaril.SSA.Krishnaswami.Conc.ThreadTot.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Conc.Thread.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Conc.ValidTot.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/ThreadTot.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l}

variable (hW1 : NomSepAlg.W1 𝔸 W)

include hW1

theorem CValidRegTRev.proof_fork {P Q : FmlIn T Γ} {F : CAssn T Γ} {φ : Fx}
    {c : CTm T Γ (.arr .unit) .reg} {r : CTm T (.base T.tid :: Γ) l .reg}
    (hP : ∀ γ, Precise T.sem (P.at γ)) (hH : ∀ γ, ∀ p ∈ T.sem (P.at γ), NoHeld p)
    (hc : CValidRegTRev (.arr .unit ((obsA T (.unit :: Γ) Q.lv ∅).star Q.wk.assn) φ) c
      ((obsA T Γ Q.lv ∅).star P.assn))
    (hr : CValidRegTRev L.wk r ((handle (.var .z) Q.wk).star F.wk)) :
    CValidRegTRev L (.fork P Q c r) (P.assn.star F) := fun γ q hq D hD hqD m O ha => by
  obtain ⟨q₁, f, ⟨hq₁, hn₁⟩, hf, hj⟩ := hq
  rw [psupp hW1 hj.1] at hqD
  have hq₁D : supp (𝔸 := 𝔸) q₁.1 ⊆ D := Finset.union_subset_left hqD
  have hfD : supp (𝔸 := 𝔸) f.1 ⊆ D := Finset.union_subset_right hqD
  have hq2 : q.2 = f.2 := by
    have := hj.2
    rw [hn₁] at this
    exact join_func this (Obs.join_none_left f.2)
  have hs := supports_mono hD ((CTm.fork P Q c r).supports_den γ)
  unfold SafeAtTRev
  rw [CTm.den_fork] at hs ⊢
  refine Machine.safeDTot_forkRev hs (hP γ) hq₁ hj.1 (fun _ => hH γ _ hq₁)
    fun a ha' => ⟨?_, fun pp' hpp => ?_⟩
  · -- the child
    have h0 := hc γ (q₁.1, Obs.obs Q.lv ∅) ⟨(emp, Obs.obs Q.lv ∅), (q₁.1, Obs.none),
      ⟨rfl, rfl⟩, ⟨hq₁, rfl⟩, join_obs q₁.1 _⟩ (insert a D) (hD.trans (Finset.subset_insert a D))
      (hq₁D.trans (Finset.subset_insert a D)) Q.lv ∅ (Obs.allows_self _ _)
    rw [Q.lvl_at γ]
    refine Machine.SafeDTotRev.bind (sd := ∅) (fun π _ _ => Tree.smul_stopT π)
      (Finset.empty_subset _)
      (Machine.SafeDTotRev.conseq h0 (fun _ _ => subset_rfl) fun _ _ _ hy => hy.elim)
      fun O' D' x p' _ _ hm => ?_
    obtain ⟨⟨e, pq, ⟨he, heo⟩, ⟨hpq, hpq2⟩, hj'⟩, -⟩ := hm
    have hp' : p' = pq.1 := by
      have h2 : Join e.1 pq.1 p' := hj'.1
      rw [he] at h2
      exact join_func h2 (join_comm (join_emp pq.1))
    have hO' : O' = ∅ := by
      have h2 : Join e.2 pq.2 ((Obs.obs Q.lv ∅).set O') := hj'.2
      rw [heo, hpq2] at h2
      have e2 := join_func h2 (Obs.join_none_right _)
      simp only [Obs.set_obs, Obs.obs.injEq] at e2
      exact e2.2
    rw [Tree.stopT_eq]
    refine Machine.safeDTot_stopRev ?_ ⟨?_, fun _ => hO'⟩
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
      hppD m O (hq2 ▸ ha)
    unfold SafeAtTRev at this
    simp only [postT_wk] at this
    rw [hq2]
    exact this

theorem CValidRegTRev.proof_join {Q : FmlIn T Γ} {F : CAssn T Γ} {v : Tm S .pure Γ (.base T.tid)}
    {r : CTm T Γ l .reg} {m₀ : WithTop ℕ} {O₀ : Finset ℕ} (hb : Below Q.lv m₀ O₀)
    (hr : CValidRegTRev L r (((obsA T Γ m₀ O₀).star Q.assn).star F)) :
    CValidRegTRev L (.join v r) (((obsA T Γ m₀ O₀).star (handle v Q)).star F) :=
  fun γ q hq D hD hqD m O ha => by
    obtain ⟨q₁, f, ⟨qo, qh, ⟨ho1, ho2⟩, ⟨hh1, hh2⟩, hj₀⟩, hf, hj⟩ := hq
    have h11 : q₁.1 = hdl W (T.tidN.nm (I.val v γ)) (Q.at γ) := by
      have := hj₀.1
      rw [ho1, hh1] at this
      exact join_func this (join_comm (join_emp _))
    have h12 : q₁.2 = Obs.obs m₀ O₀ := by
      have := hj₀.2
      rw [ho2, hh2] at this
      exact join_func this (Obs.join_none_right _)
    have hf2 : f.2 = Obs.none := by
      have := hj.2
      rw [h12] at this
      rcases Obs.join_iff.1 this with ⟨h, -⟩ | ⟨h, -⟩
      · exact (Obs.noConfusion h)
      · exact h
    have hq2 : q.2 = Obs.obs m₀ O₀ := by
      have := hj.2
      rw [h12, hf2] at this
      exact join_func this (Obs.join_none_right _)
    rw [hq2] at ha
    obtain ⟨rfl, rfl⟩ := Obs.allows_obs.1 ha
    have hj1 : Join f.1 (hdl W (T.tidN.nm (I.val v γ)) (Q.at γ)) q.1 := by
      have := hj.1
      rw [h11] at this
      exact join_comm this
    rw [psupp hW1 hj1] at hqD
    have hfD : supp (𝔸 := 𝔸) f.1 ⊆ D := Finset.union_subset_left hqD
    have hs := supports_mono hD ((CTm.join v r).supports_den γ)
    unfold SafeAtTRev
    rw [CTm.den_join] at hs ⊢
    refine Machine.safeDTot_joinRev hs hj1 (fun _ => by rw [Q.lvl_at γ]; exact hb)
      fun pq hpq p' hp' => ?_
    have hmem : ((p', Obs.obs m₀ O₀) : LPart 𝔸 W T.Fml) ∈
        (((obsA T Γ m₀ O₀).star Q.assn).star F).sat γ := by
      refine ⟨(pq, Obs.obs m₀ O₀), f, ⟨(emp, Obs.obs m₀ O₀), (pq, Obs.none), ⟨rfl, rfl⟩,
        ⟨hpq, rfl⟩, join_obs pq _⟩, hf, join_comm hp', ?_⟩
      show Join (Obs.obs m₀ O₀) f.2 (Obs.obs m₀ O₀)
      rw [hf2]
      exact Obs.join_none_right _
    have := hr γ (p', Obs.obs m₀ O₀) hmem (D ∪ supp pq) (hD.trans Finset.subset_union_left)
      (by rw [psupp hW1 hp']; exact Finset.union_subset_union_left hfD) m₀ O₀
      (Obs.allows_self _ _)
    unfold SafeAtTRev at this
    rw [hq2]
    exact this

theorem CValidRegTRev.proof_detach {Q : FmlIn T Γ} {F : CAssn T Γ} {v : Tm S .pure Γ (.base T.tid)}
    {r : CTm T Γ l .reg} (he : ∀ γ, ∀ pq ∈ T.sem (Q.at γ), pq = emp) (hr : CValidRegTRev L r F) :
    CValidRegTRev L (.detach v r) ((handle v Q).star F) := fun γ q hq D hD hqD m O ha => by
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
  unfold SafeAtTRev
  rw [CTm.den_detach] at hs ⊢
  refine Machine.safeDTot_detachRev hs hj1 (he γ) ?_
  have := hr γ f hf D hD hfD m O (hq2 ▸ ha)
  unfold SafeAtTRev at this
  rw [hq2]
  exact this

theorem CValidRegTRev.proof_newlock {R : FmlIn T Γ} {F : CAssn T Γ} {r : CTm T (.base T.lck :: Γ) l .reg}
    (hR : ∀ γ, Precise T.sem (R.at γ)) (hH : ∀ γ, ∀ p ∈ T.sem (R.at γ), NoHeld p)
    (hr : CValidRegTRev L.wk r ((lockARev 1 one_pos (le_refl 1) (.var .z) R.wk).star F.wk)) :
    CValidRegTRev L (.newlock R r) (R.assn.star F) := fun γ q hq D hD hqD m O ha => by
  obtain ⟨q₁, f, ⟨hq₁, hn₁⟩, hf, hj⟩ := hq
  rw [psupp hW1 hj.1] at hqD
  have hfD : supp (𝔸 := 𝔸) f.1 ⊆ D := Finset.union_subset_right hqD
  have hq2 : q.2 = f.2 := by
    have := hj.2
    rw [hn₁] at this
    exact join_func this (Obs.join_none_left f.2)
  have hs := supports_mono hD ((CTm.newlock R r).supports_den γ)
  unfold SafeAtTRev
  rw [CTm.den_newlock] at hs ⊢
  refine Machine.safeDTot_newlockRev hs (hR γ) hq₁ hj.1 (fun _ => hH γ _ hq₁) fun ℓ hl p' hp' => ?_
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
    (insert ℓ D) hsub hp'D m O (hq2 ▸ ha)
  unfold SafeAtTRev at this
  simp only [postT_wk] at this
  rw [hq2]
  exact this

theorem CValidRegTRev.proof_acquire {R : FmlIn T Γ} {F : CAssn T Γ} {v : Tm S .pure Γ (.base T.lck)}
    {r : CTm T Γ l .reg} {m₀ : WithTop ℕ} {O₀ : Finset ℕ} {x : ℚ} {hx : 0 < x} {hx' : x ≤ 1}
    (hb : Below R.lv m₀ O₀)
    (hr : CValidRegTRev L r ((((obsA T Γ m₀ (insert R.lv O₀)).star R.assn).star
      (heldARev x hx hx' v R)).star F)) :
    CValidRegTRev L (.acquire v r) (((obsA T Γ m₀ O₀).star (lockARev x hx hx' v R)).star F) :=
  fun γ q hq D hD hqD m O ha => by
    obtain ⟨q₁, f, ⟨qo, qc, ⟨ho1, ho2⟩, ⟨hc1, hc2, hc3⟩, hj₀⟩, hf, hj⟩ := hq
    have h11 : q₁.1 = cellAt x hx hx' false v R γ := by
      have := hj₀.1
      rw [ho1, hc1] at this
      exact join_func this (join_comm (join_emp _))
    have h12 : q₁.2 = Obs.obs m₀ O₀ := by
      have := hj₀.2
      rw [ho2, hc2] at this
      exact join_func this (Obs.join_none_right _)
    have hf2 : f.2 = Obs.none := by
      have := hj.2
      rw [h12] at this
      rcases Obs.join_iff.1 this with ⟨h, -⟩ | ⟨h, -⟩
      · exact (Obs.noConfusion h)
      · exact h
    have hq2 : q.2 = Obs.obs m₀ O₀ := by
      have := hj.2
      rw [h12, hf2] at this
      exact join_func this (Obs.join_none_right _)
    rw [hq2] at ha
    obtain ⟨rfl, rfl⟩ := Obs.allows_obs.1 ha
    have hs := supports_mono hD ((CTm.acquire v r).supports_den γ)
    have hj1 : Join f.1 (cell W (T.lckN.nm (I.val v γ)) ⟨x, false, R.at γ, hx, hx'⟩) q.1 := by
      have := hj.1
      rw [h11] at this
      exact join_comm this
    rw [psupp hW1 hj1] at hqD
    unfold SafeAtTRev
    rw [CTm.den_acquire] at hs ⊢
    refine Machine.safeDTot_acquireRev hs (cl := ⟨x, false, R.at γ, hx, hx'⟩) rfl hj1
      (fun _ => ?_) fun pR hpR p₁ p' h1 h2 => ?_
    · show Below (T.lvl (R.at γ)) m₀ O₀
      rw [R.lvl_at γ]
      exact hb
    have hp'D : supp (𝔸 := 𝔸) p' ⊆ D ∪ supp pR := by
      rw [psupp hW1 h2, psupp hW1 h1, supp_cell_setHeld]
      exact Finset.union_subset_union_left hqD
    obtain ⟨bc, h3, h4⟩ := join_assoc h1 h2
    have hmem : ((p', Obs.obs m₀ (insert R.lv O₀)) : LPart 𝔸 W T.Fml) ∈
        ((((obsA T Γ m₀ (insert R.lv O₀)).star R.assn).star (heldARev x hx hx' v R)).star F).sat
          γ := by
      refine ⟨(bc, Obs.obs m₀ (insert R.lv O₀)), f, ⟨(pR, Obs.obs m₀ (insert R.lv O₀)),
        (cellAt x hx hx' true v R γ, Obs.none), ⟨(emp, Obs.obs m₀ (insert R.lv O₀)),
          (pR, Obs.none), ⟨rfl, rfl⟩, ⟨hpR, rfl⟩, join_obs pR _⟩, ⟨rfl, rfl, hc3⟩, ?_⟩, hf, ?_⟩
      · exact ⟨join_comm h3, Obs.join_none_right _⟩
      · refine ⟨join_comm h4, ?_⟩
        show Join (Obs.obs m₀ (insert R.lv O₀)) f.2 (Obs.obs m₀ (insert R.lv O₀))
        rw [hf2]
        exact Obs.join_none_right _
    have := hr γ (p', Obs.obs m₀ (insert R.lv O₀)) hmem (D ∪ supp pR)
      (hD.trans Finset.subset_union_left) hp'D m₀ (insert R.lv O₀) (Obs.allows_self _ _)
    unfold SafeAtTRev at this
    show I.Mt.SafeDTotRev True T.sem T.lvl _ _ (D ∪ supp pR) (r.den γ) p' m₀
      (insert (T.lvl (R.at γ)) O₀)
    rw [R.lvl_at γ, hq2]
    exact Machine.SafeDTotRev.conseq this (fun O'' _ => postT_obs L γ m₀ _ _ _ _ O'')
      fun _ _ => subset_rfl

theorem CValidRegTRev.proof_release {R : FmlIn T Γ} {F : CAssn T Γ} {v : Tm S .pure Γ (.base T.lck)}
    {r : CTm T Γ l .reg} {m₀ : WithTop ℕ} {O₀ : Finset ℕ} {x : ℚ} {hx : 0 < x} {hx' : x ≤ 1}
    (hH : ∀ γ, ∀ p ∈ T.sem (R.at γ), NoHeld p)
    (hr : CValidRegTRev L r (((obsA T Γ m₀ (O₀.erase R.lv)).star (lockARev x hx hx' v R)).star F)) :
    CValidRegTRev L (.release v r)
      ((((obsA T Γ m₀ O₀).star R.assn).star (heldARev x hx hx' v R)).star F) :=
  fun γ q hq D hD hqD m O ha => by
    obtain ⟨q₁, f, ⟨q₂, qc, ⟨qo, qR, ⟨ho1, ho2⟩, ⟨hR1, hR2⟩, hj₀⟩, ⟨hc1, hc2, hc3⟩, hj₁⟩, hf, hj⟩ := hq
    have h21 : q₂.1 = qR.1 := by
      have := hj₀.1
      rw [ho1] at this
      exact join_func this (join_comm (join_emp _))
    have h22 : q₂.2 = Obs.obs m₀ O₀ := by
      have := hj₀.2
      rw [ho2, hR2] at this
      exact join_func this (Obs.join_none_right _)
    have h12 : q₁.2 = Obs.obs m₀ O₀ := by
      have := hj₁.2
      rw [h22, hc2] at this
      exact join_func this (Obs.join_none_right _)
    have hf2 : f.2 = Obs.none := by
      have := hj.2
      rw [h12] at this
      rcases Obs.join_iff.1 this with ⟨h, -⟩ | ⟨h, -⟩
      · exact (Obs.noConfusion h)
      · exact h
    have hq2 : q.2 = Obs.obs m₀ O₀ := by
      have := hj.2
      rw [h12, hf2] at this
      exact join_func this (Obs.join_none_right _)
    rw [hq2] at ha
    obtain ⟨rfl, rfl⟩ := Obs.allows_obs.1 ha
    have hjR : Join qR.1 (cellAt x hx hx' true v R γ) q₁.1 := by
      have := hj₁.1
      rwa [h21, hc1] at this
    obtain ⟨p₀, h5, h6⟩ : ∃ p₀, Join qR.1 f.1 p₀ ∧
        Join p₀ (cellAt x hx hx' true v R γ) q.1 := by
      obtain ⟨cf, h1, h2⟩ := join_assoc hjR hj.1
      obtain ⟨p₀, h3, h4⟩ := join_assoc' h2 (join_comm h1)
      exact ⟨p₀, h3, h4⟩
    have hs := supports_mono hD ((CTm.release v r).supports_den γ)
    unfold SafeAtTRev
    rw [CTm.den_release] at hs ⊢
    refine Machine.safeDTot_releaseRev hs (cl := ⟨x, true, R.at γ, hx, hx'⟩) rfl hc3 h6 hR1 h5
      (fun _ => hH γ _ hR1) fun p' hp' => ?_
    have hp'D : supp (𝔸 := 𝔸) p' ⊆ D := by
      have e1 : supp (𝔸 := 𝔸) q.1 = supp p₀ ∪ supp (cell W (T.lckN.nm (I.val v γ))
          (⟨x, true, R.at γ, hx, hx'⟩ : LCell T.Fml)) := psupp hW1 h6
      rw [e1, psupp hW1 h5] at hqD
      rw [psupp hW1 hp', supp_cell_setHeld]
      exact Finset.union_subset
        ((Finset.subset_union_right.trans Finset.subset_union_left).trans hqD)
        (Finset.subset_union_right.trans hqD)
    have hmem : ((p', Obs.obs m₀ (O₀.erase R.lv)) : LPart 𝔸 W T.Fml) ∈
        (((obsA T Γ m₀ (O₀.erase R.lv)).star (lockARev x hx hx' v R)).star F).sat γ := by
      refine ⟨(cellAt x hx hx' false v R γ, Obs.obs m₀ (O₀.erase R.lv)), f,
        ⟨(emp, Obs.obs m₀ (O₀.erase R.lv)), (cellAt x hx hx' false v R γ, Obs.none), ⟨rfl, rfl⟩,
          ⟨rfl, rfl, hc3⟩, join_obs _ _⟩, hf, join_comm hp', ?_⟩
      show Join (Obs.obs m₀ (O₀.erase R.lv)) f.2 (Obs.obs m₀ (O₀.erase R.lv))
      rw [hf2]
      exact Obs.join_none_right _
    have := hr γ (p', Obs.obs m₀ (O₀.erase R.lv)) hmem D hD hp'D m₀ (O₀.erase R.lv)
      (Obs.allows_self _ _)
    unfold SafeAtTRev at this
    show I.Mt.SafeDTotRev True T.sem T.lvl _ _ D (r.den γ) p' m₀ (O₀.erase (T.lvl (R.at γ)))
    rw [R.lvl_at γ, hq2]
    exact Machine.SafeDTotRev.conseq this (fun O'' _ => postT_obs L γ m₀ _ _ _ _ O'')
      fun _ _ => subset_rfl

theorem CValidRegTRev.proof_destroy {R : FmlIn T Γ} {F : CAssn T Γ} {v : Tm S .pure Γ (.base T.lck)}
    {r : CTm T Γ l .reg} (hr : CValidRegTRev L r (R.assn.star F)) :
    CValidRegTRev L (.destroy v r) ((lockARev 1 one_pos (le_refl 1) v R).star F) :=
  fun γ q hq D hD hqD m O ha => by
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
    unfold SafeAtTRev
    rw [CTm.den_destroy] at hs ⊢
    refine Machine.safeDTot_destroyRev hs hj1 fun pR hpR p' hp' => ?_
    have := hr γ (p', f.2) ⟨(pR, Obs.none), f, ⟨hpR, rfl⟩, hf, join_none (join_comm hp') f.2⟩
      (D ∪ supp pR) (hD.trans Finset.subset_union_left)
      (by rw [psupp hW1 hp']; exact Finset.union_subset_union_left hfD) m O (hq2 ▸ ha)
    unfold SafeAtTRev at this
    rw [hq2]
    exact this

end Ref

end SSA
