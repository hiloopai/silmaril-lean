module

public import Silmaril.SSA.Krishnaswami9BA.Conc.ThreadTot.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.Thread.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.ValidTot.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/ThreadTot.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

public section

namespace SSA.Designated

open _root_.SSA.Ref

open _root_.SSA.Designated.SC

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩} {l : S.LTy}

theorem proof_postPT_obs (Post : PostL T l) (m : WithTop ℕ) (O₁ O₂ O O' O'' : Finset ℕ) :
    postPT Post (Obs.obs m O₁) O O'' ⊆ postPT Post (Obs.obs m O₂) O' O'' :=
  fun _ hy => ⟨hy.1, fun h => Obs.noConfusion h⟩

variable (hW1 : NomSepAlg.W1 𝔸 W)

include hW1

theorem proof_scTot_fork : (scTot T).ForkT :=
  fun {Γ l Post P Q F φ γ c d} hP hH hc hr (q : LPart 𝔸 W T.Fml) hq D hD hs hqD m O ha => by
  change supp (𝔸 := 𝔸) q.1 ⊆ D at hqD
  change q ∈ _ at hq
  have hne : ((P.assn.star F).sat γ).Nonempty := ⟨q, hq⟩
  obtain ⟨q₁, f, ⟨hq₁, hn₁⟩, hf, hj⟩ := hq
  rw [psupp hW1 hj.1] at hqD
  have hq₁D : supp (𝔸 := 𝔸) q₁.1 ⊆ D := Finset.union_subset_left hqD
  have hfD : supp (𝔸 := 𝔸) f.1 ⊆ D := Finset.union_subset_right hqD
  have hq2 : q.2 = f.2 := by
    have := hj.2
    rw [hn₁] at this
    exact join_func this (Obs.join_none_left f.2)
  show SafePT Post D _ q _ _
  unfold SC.SafePT
  refine Machine.safeDTot_forkRev hs (hP hne) hq₁ hj.1 (fun _ => hH hne _ hq₁)
    fun a ha' => ⟨?_, fun pp' hpp => ?_⟩
  · -- the child
    have h0 := hc (q₁.1, Obs.obs Q.lv ∅) ⟨⟨(emp, Obs.obs Q.lv ∅), (q₁.1, Obs.none),
      ⟨rfl, rfl⟩, ⟨hq₁, rfl⟩, join_obs q₁.1 _⟩, hne⟩ (insert a D)
      (hD.trans (Finset.subset_insert a D))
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
    have this : SafePT Post _ _ _ _ _ := hr a (pp', f.2)
      ⟨(hdl W a (Q.at γ), Obs.none), f, hh, hf, join_none (join_comm hpp) f.2⟩ (insert a D) hsub
      hppD m O (hq2 ▸ ha)
    rw [hq2]
    exact this

theorem proof_scTot_join : (scTot T).JoinT :=
  fun {Γ l Post Q F v m₀ O₀ γ c} hb hr (q : LPart 𝔸 W T.Fml) hq D hD hs hqD m O ha => by
    change supp (𝔸 := 𝔸) q.1 ⊆ D at hqD
    change q ∈ _ at hq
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
    show SafePT Post D _ q _ _
    unfold SC.SafePT
    refine Machine.safeDTot_joinRev hs hj1 (fun _ => by rw [Q.lvl_at γ]; exact hb)
      fun pq hpq p' hp' => ?_
    have hmem : ((p', Obs.obs m₀ O₀) : LPart 𝔸 W T.Fml) ∈
        (((obsA T Γ m₀ O₀).star Q.assn).star F).sat γ := by
      refine ⟨(pq, Obs.obs m₀ O₀), f, ⟨(emp, Obs.obs m₀ O₀), (pq, Obs.none), ⟨rfl, rfl⟩,
        ⟨hpq, rfl⟩, join_obs pq _⟩, hf, join_comm hp', ?_⟩
      show Join (Obs.obs m₀ O₀) f.2 (Obs.obs m₀ O₀)
      rw [hf2]
      exact Obs.join_none_right _
    have this : SafePT Post _ _ _ _ _ := hr (p', Obs.obs m₀ O₀) hmem (D ∪ supp pq)
      (hD.trans Finset.subset_union_left)
      (by show supp (𝔸 := 𝔸) p' ⊆ _; rw [psupp hW1 hp']; exact Finset.union_subset_union_left hfD)
      m₀ O₀
      (Obs.allows_self _ _)
    rw [hq2]
    exact this

theorem proof_scTot_detach : (scTot T).Detach :=
  fun {Γ l Post Q F v γ c} he hr (q : LPart 𝔸 W T.Fml) hq D hD hs hqD m O ha => by
  change supp (𝔸 := 𝔸) q.1 ⊆ D at hqD
  change q ∈ _ at hq
  obtain ⟨q₁, f, ⟨hq₁, hn₁⟩, hf, hj⟩ := hq
  rw [psupp hW1 hj.1] at hqD
  have hfD : supp (𝔸 := 𝔸) f.1 ⊆ D := Finset.union_subset_right hqD
  have hq2 : q.2 = f.2 := by
    have := hj.2
    rw [hn₁] at this
    exact join_func this (Obs.join_none_left f.2)
  have hj1 : Join f.1 (hdl W (T.tidN.nm (I.val v γ)) (Q.at γ)) q.1 := by
    have := hj.1
    rw [hq₁] at this
    exact join_comm this
  show SafePT Post D _ q _ _
  unfold SC.SafePT
  refine Machine.safeDTot_detachRev hs hj1 he ?_
  have this : SafePT Post _ _ _ _ _ := hr f hf D hD hfD m O (hq2 ▸ ha)
  rw [hq2]
  exact this

theorem proof_scTot_newlock {tot : Prop} (ht : tot) : (scTot T).Newlock tot :=
  fun {Γ l Post R F γ d} hR hH hr (q : LPart 𝔸 W T.Fml) hq D hD hs hqD m O ha => by
  change supp (𝔸 := 𝔸) q.1 ⊆ D at hqD
  change q ∈ _ at hq
  have hne : ((R.assn.star F).sat γ).Nonempty := ⟨q, hq⟩
  obtain ⟨q₁, f, ⟨hq₁, hn₁⟩, hf, hj⟩ := hq
  rw [psupp hW1 hj.1] at hqD
  have hfD : supp (𝔸 := 𝔸) f.1 ⊆ D := Finset.union_subset_right hqD
  have hq2 : q.2 = f.2 := by
    have := hj.2
    rw [hn₁] at this
    exact join_func this (Obs.join_none_left f.2)
  show SafePT Post D _ q _ _
  unfold SC.SafePT
  refine Machine.safeDTot_newlockRev hs (hR hne) hq₁ hj.1 (fun _ => hH ht hne _ hq₁)
    fun ℓ hl p' hp' => ?_
  have hsub : supp (𝔸 := 𝔸) ((γ, T.lckN.of ℓ) : I.env (.base T.lck :: Γ)) ⊆ insert ℓ D := by
    refine (Finset.subset_of_eq (supp_cons (A := .base T.lck) γ (T.lckN.of ℓ))).trans ?_
    refine Finset.union_subset (hD.trans (Finset.subset_insert ℓ D)) ((T.lckN.supp_of ℓ).trans ?_)
    exact Finset.singleton_subset_iff.2 (Finset.mem_insert_self ℓ D)
  have hp'D : supp (𝔸 := 𝔸) p' ⊆ insert ℓ D := by
    rw [psupp hW1 hp', supp_cell]
    exact Finset.union_subset (hfD.trans (Finset.subset_insert ℓ D))
      (Finset.insert_subset_insert ℓ ((R.supp_at γ).trans hD))
  have hc : ((cell W ℓ (LCell.full false (R.at γ)), Obs.none) : LPart 𝔸 W T.Fml) ∈
      (lockA 1 one_pos (le_refl 1) (.var .z) R.wk).sat
        ((γ, T.lckN.of ℓ) : I.env (.base T.lck :: Γ)) := by
    refine ⟨?_, rfl, hR hne⟩
    show cell W ℓ (LCell.full false (R.at γ)) =
      cell W (T.lckN.nm (I.val (.var .z) ((γ, T.lckN.of ℓ) : I.env (.base T.lck :: Γ))))
        ⟨1, false, R.at γ, one_pos, le_refl 1⟩
    rw [val_var_z, T.lckN.nm_of]
    rfl
  have this : SafePT Post _ _ _ _ _ := hr ℓ (p', f.2)
    ⟨(cell W ℓ (LCell.full false (R.at γ)), Obs.none), f, hc, hf, join_none (join_comm hp') f.2⟩
    (insert ℓ D) hsub hp'D m O (hq2 ▸ ha)
  rw [hq2]
  exact this

theorem proof_scTot_acquire {tot : Prop} (ht : tot) : (scTot T).Acquire tot :=
  fun {Γ l Post R F v m₀ O₀ x hx hx' γ c} hb hr (q : LPart 𝔸 W T.Fml) hq D hD hs hqD m O ha => by
    change supp (𝔸 := 𝔸) q.1 ⊆ D at hqD
    change q ∈ _ at hq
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
    have hj1 : Join f.1 (cell W (T.lckN.nm (I.val v γ)) ⟨x, false, R.at γ, hx, hx'⟩) q.1 := by
      have := hj.1
      rw [h11] at this
      exact join_comm this
    rw [psupp hW1 hj1] at hqD
    show SafePT Post D _ q _ _
    unfold SC.SafePT
    refine Machine.safeDTot_acquireRev hs (cl := ⟨x, false, R.at γ, hx, hx'⟩) rfl hj1
      (fun _ => ?_) fun pR hpR p₁ p' h1 h2 => ?_
    · show Below (T.lvl (R.at γ)) m₀ O₀
      rw [R.lvl_at γ]
      exact hb ht
    have hp'D : supp (𝔸 := 𝔸) p' ⊆ D ∪ supp pR := by
      rw [psupp hW1 h2, psupp hW1 h1, supp_cell_setHeld]
      exact Finset.union_subset_union_left hqD
    obtain ⟨bc, h3, h4⟩ := join_assoc h1 h2
    have hmem : ((p', Obs.obs m₀ (insert R.lv O₀)) : LPart 𝔸 W T.Fml) ∈
        ((((obsA T Γ m₀ (insert R.lv O₀)).star R.assn).star (heldA x hx hx' v R)).star F).sat
          γ := by
      refine ⟨(bc, Obs.obs m₀ (insert R.lv O₀)), f, ⟨(pR, Obs.obs m₀ (insert R.lv O₀)),
        (cellAt x hx hx' true v R γ, Obs.none), ⟨(emp, Obs.obs m₀ (insert R.lv O₀)),
          (pR, Obs.none), ⟨rfl, rfl⟩, ⟨hpR, rfl⟩, join_obs pR _⟩, ⟨rfl, rfl, hc3⟩, ?_⟩, hf, ?_⟩
      · exact ⟨join_comm h3, Obs.join_none_right _⟩
      · refine ⟨join_comm h4, ?_⟩
        show Join (Obs.obs m₀ (insert R.lv O₀)) f.2 (Obs.obs m₀ (insert R.lv O₀))
        rw [hf2]
        exact Obs.join_none_right _
    have this : SafePT Post _ _ _ _ _ := hr (p', Obs.obs m₀ (insert R.lv O₀)) hmem (D ∪ supp pR)
      (hD.trans Finset.subset_union_left) hp'D m₀ (insert R.lv O₀) (Obs.allows_self _ _)
    show I.Mt.SafeDTotRev True T.sem T.lvl _ _ (D ∪ supp pR) c p' m₀
      (insert (T.lvl (R.at γ)) O₀)
    rw [R.lvl_at γ, hq2]
    exact Machine.SafeDTotRev.conseq this (fun O'' _ => proof_postPT_obs Post m₀ _ _ _ _ O'')
      fun _ _ => subset_rfl

theorem proof_scTot_release {tot : Prop} (ht : tot) : (scTot T).Release tot :=
  fun {Γ l Post R F v m₀ O₀ x hx hx' γ c} hH hr (q : LPart 𝔸 W T.Fml) hq D hD hs hqD m O ha => by
    change supp (𝔸 := 𝔸) q.1 ⊆ D at hqD
    change q ∈ _ at hq
    obtain ⟨q₁, f, ⟨q₂, qc, ⟨qo, qR, ⟨ho1, ho2⟩, ⟨hR1, hR2⟩, hj₀⟩, ⟨hc1, hc2, hc3⟩, hj₁⟩, hf, hj⟩ :=
      hq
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
    show SafePT Post D _ q _ _
    unfold SC.SafePT
    refine Machine.safeDTot_releaseRev hs (cl := ⟨x, true, R.at γ, hx, hx'⟩) rfl hc3 h6 hR1 h5
      (fun _ => hH ht _ hR1) fun p' hp' => ?_
    have hp'D : supp (𝔸 := 𝔸) p' ⊆ D := by
      have e1 : supp (𝔸 := 𝔸) q.1 = supp p₀ ∪ supp (cell W (T.lckN.nm (I.val v γ))
          (⟨x, true, R.at γ, hx, hx'⟩ : LCell T.Fml)) := psupp hW1 h6
      rw [e1, psupp hW1 h5] at hqD
      rw [psupp hW1 hp', supp_cell_setHeld]
      exact Finset.union_subset
        ((Finset.subset_union_right.trans Finset.subset_union_left).trans hqD)
        (Finset.subset_union_right.trans hqD)
    have hmem : ((p', Obs.obs m₀ (O₀.erase R.lv)) : LPart 𝔸 W T.Fml) ∈
        (((obsA T Γ m₀ (O₀.erase R.lv)).star (lockA x hx hx' v R)).star F).sat γ := by
      refine ⟨(cellAt x hx hx' false v R γ, Obs.obs m₀ (O₀.erase R.lv)), f,
        ⟨(emp, Obs.obs m₀ (O₀.erase R.lv)), (cellAt x hx hx' false v R γ, Obs.none), ⟨rfl, rfl⟩,
          ⟨rfl, rfl, hc3⟩, join_obs _ _⟩, hf, join_comm hp', ?_⟩
      show Join (Obs.obs m₀ (O₀.erase R.lv)) f.2 (Obs.obs m₀ (O₀.erase R.lv))
      rw [hf2]
      exact Obs.join_none_right _
    have this : SafePT Post _ _ _ _ _ := hr (p', Obs.obs m₀ (O₀.erase R.lv)) hmem D hD hp'D m₀
      (O₀.erase R.lv)
      (Obs.allows_self _ _)
    show I.Mt.SafeDTotRev True T.sem T.lvl _ _ D c p' m₀ (O₀.erase (T.lvl (R.at γ)))
    rw [R.lvl_at γ, hq2]
    exact Machine.SafeDTotRev.conseq this (fun O'' _ => proof_postPT_obs Post m₀ _ _ _ _ O'')
      fun _ _ => subset_rfl

theorem proof_scTot_destroy : (scTot T).Destroy :=
  fun {Γ l Post R F v γ c} hr (q : LPart 𝔸 W T.Fml) hq D hD hs hqD m O ha => by
    change supp (𝔸 := 𝔸) q.1 ⊆ D at hqD
    change q ∈ _ at hq
    obtain ⟨q₁, f, ⟨hq₁, hn₁, -⟩, hf, hj⟩ := hq
    rw [psupp hW1 hj.1] at hqD
    have hfD : supp (𝔸 := 𝔸) f.1 ⊆ D := Finset.union_subset_right hqD
    have hq2 : q.2 = f.2 := by
      have := hj.2
      rw [hn₁] at this
      exact join_func this (Obs.join_none_left f.2)
    have hj1 : Join f.1 (cell W (T.lckN.nm (I.val v γ)) (LCell.full false (R.at γ))) q.1 := by
      have := hj.1
      rw [hq₁] at this
      exact join_comm this
    show SafePT Post D _ q _ _
    unfold SC.SafePT
    refine Machine.safeDTot_destroyRev hs hj1 fun pR hpR p' hp' => ?_
    have this : SafePT Post _ _ _ _ _ := hr (p', f.2)
      ⟨(pR, Obs.none), f, ⟨hpR, rfl⟩, hf, join_none (join_comm hp') f.2⟩
      (D ∪ supp pR) (hD.trans Finset.subset_union_left)
      (by show supp (𝔸 := 𝔸) p' ⊆ _; rw [psupp hW1 hp']; exact Finset.union_subset_union_left hfD)
      m O (hq2 ▸ ha)
    rw [hq2]
    exact this

end Ref

end SSA.Designated
