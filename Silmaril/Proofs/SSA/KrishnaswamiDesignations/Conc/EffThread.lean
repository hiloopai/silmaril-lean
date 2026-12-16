module

public import Silmaril.SSA.Krishnaswami9BA.Conc.EffThread.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.EffValid.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.Thread.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/EffThread.lean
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
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩} {Γ : Ctx S} {ξ : Comp Γ} {Es : EffSem I}

section Rules

variable {l : S.LTy} {L : LTyR T.parts Γ l}

variable (hW1 : NomSepAlg.W1 𝔸 W)

include hW1

theorem _root_.SSA.Designated.SC.CEffReg.proof_fork {P Q : FmlIn T Γ} {F : CAssn T Γ} {φ δc δ : Fx}
    {c : CTm T Γ ξ (.arr .unit) .reg} {r : CTm T (.base T.tid :: Γ) ξ.c l .reg}
    (hP : ∀ γ, ((P.assn.star F).sat γ).Nonempty → Precise T.sem (P.at γ))
    (hc : CEffReg Es (.arr .unit ((obsAny T (.unit :: Γ)).star Q.wk.assn) φ) c
      (((obsA T Γ Q.lv ∅).star P.assn).and (P.assn.star F).ceil) δc)
    (hr : CEffReg Es L.wk r ((handle (.var .z) Q.wk).star F.wk) δ) :
    CEffReg Es L (.fork P Q c r) (P.assn.star F) (Fx.nbOnly.both (δc.both δ)) :=
    fun π hπ γ q hq D hD hqD => by
  have hne : ((P.assn.star F).sat γ).Nonempty := ⟨q, hq⟩
  obtain ⟨hπg, hπδ⟩ := Fx.has_both.1 hπ
  obtain ⟨q₁, f, ⟨hq₁, hn₁⟩, hf, hj⟩ := hq
  rw [psupp hW1 hj.1] at hqD
  have hq₁D : supp (𝔸 := 𝔸) q₁.1 ⊆ D := Finset.union_subset_left hqD
  have hfD : supp (𝔸 := 𝔸) f.1 ⊆ D := Finset.union_subset_right hqD
  have hq2 : q.2 = f.2 := by
    have := hj.2
    rw [hn₁] at this
    exact join_func this (Obs.join_none_left f.2)
  have hs := supports_mono hD ((CTm.fork P Q c r).supports_den γ)
  unfold SC.EffAt
  rw [CTm.den_fork] at hs ⊢
  obtain ⟨hπc, hπδ⟩ := Fx.has_both.1 hπδ
  refine Machine.piSafe_thrRev ((Es.laws π).ret _ _ _) (Fx.eq_nb_of_nbOnly hπg)
    (Machine.safeDF_forkRev hs (hP γ hne) hq₁ hj.1 fun a ha => ⟨?_, fun pp' hpp => ?_⟩)
  · -- the child
    have h0 := hc π hπc γ (q₁.1, Obs.obs Q.lv ∅) ⟨⟨(emp, Obs.obs Q.lv ∅), (q₁.1, Obs.none),
      ⟨rfl, rfl⟩, ⟨hq₁, rfl⟩, join_obs q₁.1 _⟩, hne⟩ (insert a D) (hD.trans (Finset.subset_insert a D))
      (hq₁D.trans (Finset.subset_insert a D))
    have h1 : I.Mt.PiSafeRev T.sem (Es.Ψ π) (thrGen π)
        (fun _ => postE (LTyR.arr .unit ((obsAny T (.unit :: Γ)).star Q.wk.assn) φ) γ
          (Obs.obs Q.lv ∅) π)
        (fun _ => T.sem (Q.at γ)) (insert a D) (c.den γ) q₁.1 :=
      Machine.PiSafeRev.conseq h0 (fun _ => subset_rfl) fun _ _ hy => hy.elim
    refine Machine.PiSafeRev.bind (Es.laws π) (sd := ∅) (fun π _ _ => Tree.smul_stopT π)
      (Finset.empty_subset _) h1 fun D' x p' _ _ hm => ?_
    obtain ⟨⟨O', ⟨e, pq, ⟨he, -⟩, ⟨hpq, -⟩, hj'⟩, -⟩, -⟩ := hm
    have hp' : p' = pq.1 := by
      have h2 : Join e.1 pq.1 p' := hj'.1
      rw [he] at h2
      exact join_func h2 (join_comm (join_emp pq.1))
    rw [Tree.stopT_eq]
    refine Machine.piSafe_thrRev ((Es.laws π).ret _ _ _) trivial (Machine.safeDF_stopRev ?_ ?_)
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
    have := hr π hπδ (γ, T.tidN.of a) (pp', f.2)
      ⟨(hdl W a (Q.at γ), Obs.none), f, hh, hf, join_none (join_comm hpp) f.2⟩ (insert a D) hsub
      hppD
    unfold SC.EffAt at this
    rw [postE_wk] at this
    rw [hq2]
    exact this

theorem _root_.SSA.Designated.SC.CEffReg.proof_detach {Q : FmlIn T Γ} {F : CAssn T Γ}
    {v : Tm S .pure ξ.ctx (.base T.tid)}
    {r : CTm T Γ ξ l .reg} {δ : Fx} (he : ∀ γ, ∀ pq ∈ T.sem (Q.at γ), pq = emp)
    (hr : CEffReg Es L r F δ) :
    CEffReg Es L (.detach v r) ((handle v.lg Q).star F) (Fx.nbOnly.both δ) := fun π hπ γ q hq D hD
        hqD => by
  obtain ⟨hπg, hπδ⟩ := Fx.has_both.1 hπ
  obtain ⟨q₁, f, ⟨hq₁, hn₁⟩, hf, hj⟩ := hq
  rw [psupp hW1 hj.1] at hqD
  have hfD : supp (𝔸 := 𝔸) f.1 ⊆ D := Finset.union_subset_right hqD
  have hq2 : q.2 = f.2 := by
    have := hj.2
    rw [hn₁] at this
    exact join_func this (Obs.join_none_left f.2)
  have hs := supports_mono hD ((CTm.detach v r).supports_den γ)
  have hj1 : Join f.1 (hdl W (T.tidN.nm (I.val v.lg γ)) (Q.at γ)) q.1 := by
    have := hj.1
    rw [hq₁] at this
    exact join_comm this
  unfold SC.EffAt
  rw [CTm.den_detach] at hs ⊢
  refine Machine.piSafe_thrRev ((Es.laws π).ret _ _ _) (Fx.eq_nb_of_nbOnly hπg)
    (Machine.safeDF_detachRev hs hj1 (he γ) ?_)
  have := hr π hπδ γ f hf D hD hfD
  unfold SC.EffAt at this
  rw [hq2]
  exact this

theorem _root_.SSA.Designated.SC.CEffReg.proof_newlock {R : FmlIn T Γ} {F : CAssn T Γ}
    {r : CTm T (.base T.lck :: Γ) ξ.c l .reg}
    {δ : Fx} (hR : ∀ γ, ((R.assn.star F).sat γ).Nonempty → Precise T.sem (R.at γ))
    (hr : CEffReg Es L.wk r ((lockA 1 one_pos (le_refl 1) (.var .z) R.wk).star F.wk) δ) :
    CEffReg Es L (.newlock R r) (R.assn.star F) (Fx.nbOnly.both δ) := fun π hπ γ q hq D hD hqD => by
  have hne : ((R.assn.star F).sat γ).Nonempty := ⟨q, hq⟩
  obtain ⟨hπg, hπδ⟩ := Fx.has_both.1 hπ
  obtain ⟨q₁, f, ⟨hq₁, hn₁⟩, hf, hj⟩ := hq
  rw [psupp hW1 hj.1] at hqD
  have hfD : supp (𝔸 := 𝔸) f.1 ⊆ D := Finset.union_subset_right hqD
  have hq2 : q.2 = f.2 := by
    have := hj.2
    rw [hn₁] at this
    exact join_func this (Obs.join_none_left f.2)
  have hs := supports_mono hD ((CTm.newlock R r).supports_den γ)
  unfold SC.EffAt
  rw [CTm.den_newlock] at hs ⊢
  refine Machine.piSafe_thrRev ((Es.laws π).ret _ _ _) (Fx.eq_nb_of_nbOnly hπg)
    (Machine.safeDF_newlockRev hs (hR γ hne) hq₁ hj.1 fun ℓ hl p' hp' => ?_)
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
    refine ⟨?_, rfl, hR γ hne⟩
    show cell W ℓ (LCell.full false (R.at γ)) =
      cell W (T.lckN.nm (I.val (.var .z) ((γ, T.lckN.of ℓ) : I.env (.base T.lck :: Γ))))
        ⟨1, false, R.at γ, one_pos, le_refl 1⟩
    rw [val_var_z, T.lckN.nm_of]
    rfl
  have := hr π hπδ (γ, T.lckN.of ℓ) (p', f.2)
    ⟨(cell W ℓ (LCell.full false (R.at γ)), Obs.none), f, hc, hf, join_none (join_comm hp') f.2⟩
    (insert ℓ D) hsub hp'D
  unfold SC.EffAt at this
  rw [postE_wk] at this
  rw [hq2]
  exact this

theorem _root_.SSA.Designated.SC.CEffReg.proof_release {R : FmlIn T Γ} {F : CAssn T Γ}
    {v : Tm S .pure ξ.ctx (.base T.lck)}
    {r : CTm T Γ ξ l .reg} {m : WithTop ℕ} {O : Finset ℕ} {x : ℚ} {hx : 0 < x} {hx' : x ≤ 1}
    {δ : Fx}
    (hr : CEffReg Es L r (((obsA T Γ m (O.erase R.lv)).star (lockA x hx hx' v.lg R)).star F) δ) :
    CEffReg Es L (.release v r)
      ((((obsA T Γ m O).star R.assn).star (heldA x hx hx' v.lg R)).star F) (Fx.nbOnly.both δ) :=
  fun π hπ γ q hq D hD hqD => by
    obtain ⟨hπg, hπδ⟩ := Fx.has_both.1 hπ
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
    have hjR : Join qR.1 (cellAt x hx hx' true v.lg R γ) q₁.1 := by
      have := hj₁.1
      rwa [h21, hc1] at this
    obtain ⟨p₀, h5, h6⟩ : ∃ p₀, Join qR.1 f.1 p₀ ∧
        Join p₀ (cellAt x hx hx' true v.lg R γ) q.1 := by
      obtain ⟨cf, h1, h2⟩ := join_assoc hjR hj.1
      obtain ⟨p₀, h3, h4⟩ := join_assoc' h2 (join_comm h1)
      exact ⟨p₀, h3, h4⟩
    have hs := supports_mono hD ((CTm.release v r).supports_den γ)
    unfold SC.EffAt
    rw [CTm.den_release] at hs ⊢
    refine Machine.piSafe_thrRev ((Es.laws π).ret _ _ _) (Fx.eq_nb_of_nbOnly hπg)
      (Machine.safeDF_releaseRev hs (cl := ⟨x, true, R.at γ, hx, hx'⟩) rfl hc3 h6 hR1 h5
        fun p' hp' => ?_)
    have hp'D : supp (𝔸 := 𝔸) p' ⊆ D := by
      have e1 : supp (𝔸 := 𝔸) q.1 = supp p₀ ∪ supp (cell W (T.lckN.nm (I.val v.lg γ))
          (⟨x, true, R.at γ, hx, hx'⟩ : LCell T.Fml)) := psupp hW1 h6
      rw [e1, psupp hW1 h5] at hqD
      rw [psupp hW1 hp', supp_cell_setHeld]
      exact Finset.union_subset
        ((Finset.subset_union_right.trans Finset.subset_union_left).trans hqD)
        (Finset.subset_union_right.trans hqD)
    have hmem : ((p', Obs.obs m (O.erase R.lv)) : LPart 𝔸 W T.Fml) ∈
        (((obsA T Γ m (O.erase R.lv)).star (lockA x hx hx' v.lg R)).star F).sat γ := by
      refine ⟨(cellAt x hx hx' false v.lg R γ, Obs.obs m (O.erase R.lv)), f,
        ⟨(emp, Obs.obs m (O.erase R.lv)), (cellAt x hx hx' false v.lg R γ, Obs.none), ⟨rfl, rfl⟩,
          ⟨rfl, rfl, hc3⟩, join_obs _ _⟩, hf, join_comm hp', ?_⟩
      show Join (Obs.obs m (O.erase R.lv)) f.2 (Obs.obs m (O.erase R.lv))
      rw [hf2]
      exact Obs.join_none_right _
    have := hr π hπδ γ (p', Obs.obs m (O.erase R.lv)) hmem D hD hp'D
    unfold SC.EffAt at this
    rw [hq2, ← postE_set L γ (Obs.obs m O) (O.erase R.lv) π
      (fun h => by cases (Fx.eq_nb_of_nbOnly hπg).symm.trans h)]
    exact this

theorem _root_.SSA.Designated.SC.CEffReg.proof_destroy {R : FmlIn T Γ} {F : CAssn T Γ}
    {v : Tm S .pure ξ.ctx (.base T.lck)}
    {r : CTm T Γ ξ l .reg} {δ : Fx} (hr : CEffReg Es L r (R.assn.star F) δ) :
    CEffReg Es L (.destroy v r) ((lockA 1 one_pos (le_refl 1) v.lg R).star F)
      (Fx.nbOnly.both δ) :=
  fun π hπ γ q hq D hD hqD => by
    obtain ⟨hπg, hπδ⟩ := Fx.has_both.1 hπ
    obtain ⟨q₁, f, ⟨hq₁, hn₁, -⟩, hf, hj⟩ := hq
    rw [psupp hW1 hj.1] at hqD
    have hfD : supp (𝔸 := 𝔸) f.1 ⊆ D := Finset.union_subset_right hqD
    have hq2 : q.2 = f.2 := by
      have := hj.2
      rw [hn₁] at this
      exact join_func this (Obs.join_none_left f.2)
    have hs := supports_mono hD ((CTm.destroy v r).supports_den γ)
    have hj1 : Join f.1 (cell W (T.lckN.nm (I.val v.lg γ)) (LCell.full false (R.at γ))) q.1 := by
      have := hj.1
      rw [hq₁] at this
      exact join_comm this
    unfold SC.EffAt
    rw [CTm.den_destroy] at hs ⊢
    refine Machine.piSafe_thrRev ((Es.laws π).ret _ _ _) (Fx.eq_nb_of_nbOnly hπg)
      (Machine.safeDF_destroyRev hs hj1 fun pR hpR p' hp' => ?_)
    have := hr π hπδ γ (p', f.2) ⟨(pR, Obs.none), f, ⟨hpR, rfl⟩, hf, join_none (join_comm hp') f.2⟩
      (D ∪ supp pR) (hD.trans Finset.subset_union_left)
      (by rw [psupp hW1 hp']; exact Finset.union_subset_union_left hfD)
    unfold SC.EffAt at this
    rw [hq2]
    exact this

theorem _root_.SSA.Designated.SC.CEffReg.proof_forkObs {P Q : FmlIn T Γ} {F : CAssn T Γ} {φ δc δ : Fx}
    {c : CTm T Γ ξ (.arr .unit) .reg} {r : CTm T (.base T.tid :: Γ) ξ.c l .reg}
    (hP : ∀ γ, ((P.assn.star F).sat γ).Nonempty → Precise T.sem (P.at γ))
    (hc : CEffReg Es (.arr .unit ((obsA T (.unit :: Γ) Q.lv ∅).star Q.wk.assn) φ) c
      (((obsA T Γ Q.lv ∅).star P.assn).and (P.assn.star F).ceil) δc)
    (hr : CEffReg Es L.wk r ((handle (.var .z) Q.wk).star F.wk) δ) :
    CEffReg Es L (.fork P Q c r) (P.assn.star F) (Fx.nbOnly.both (δc.both δ)) :=
  CEffReg.proof_fork hW1 hP (φ := φ) (hc.narrow (fun γ e w hw => by
    obtain ⟨a, b, ⟨ha1, ha2⟩, hb, hj⟩ := hw
    show w ∈ ((obsAny T (.unit :: Γ)).star Q.wk.assn).sat (γ, e)
    exact ⟨a, b, ⟨ha1, by rw [ha2]; exact Obs.noConfusion⟩, hb, hj⟩) fun _ _ _ => Fx.le_refl φ) hr

end Rules

end Ref

end SSA.Designated
