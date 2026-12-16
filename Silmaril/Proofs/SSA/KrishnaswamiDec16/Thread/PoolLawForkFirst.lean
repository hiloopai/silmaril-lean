module

public import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolLawForkFirst.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolLawForkFirst.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {X : Type u}

theorem proof_hdl_none_of_join {a : 𝔸} {u v w : Part 𝔸 W Fml} (h : Join u v w)
    (hu : u.2.1.val a = none) (hv : v.2.1.val a = none) : w.2.1.val a = none := by
  have hd : w.2.1.dom = u.2.1.dom ∪ v.2.1.dom := FMap.join_dom h.2.1
  refine FMap.not_mem_dom_iff.1 fun hm => ?_
  rw [hd] at hm
  rcases Finset.mem_union.1 hm with h1 | h1
  · exact FMap.not_mem_dom_iff.2 hu h1
  · exact FMap.not_mem_dom_iff.2 hv h1

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {E : Env 𝔸 W Fml X}

section Body

variable {a t : 𝔸} {Q : Fml}
  {κs : (thrSigF 𝔸 Fml S).R ⟨.inr .stop, PUnit.unit⟩ → Tree (thrSigF 𝔸 Fml S).R X}
  {Zd : Type u} {r : Zd → Tree (thrSigF 𝔸 Fml S).R X} {x : Tree (thrSigF 𝔸 Fml S).R Zd}
  {pp pp' pq ps : Part 𝔸 W Fml} {σ τ : Cfg 𝔸 S W Fml X} {g z' : Part 𝔸 W Fml}
  {ca : Tree (thrSigF 𝔸 Fml S).R X} {k k' : Zd → Tree (thrSigF 𝔸 Fml S).R X}

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
theorem FJThr.proof_no_hdl_s {cs ct : Tree (thrSigF 𝔸 Fml S).R X}
    (h : FJThr a t Q cs ct ca pp pp' pq ps σ τ) (hF : FitsAt sem τ g z') :
    ps.2.1.val a = none :=
  proof_hdl_none_of_join h.split (h.no_hdl hF h.thr_a h.ne) (not_mem_of_join_hdl h.hd)

theorem FJThr.proof_not_join {ct : Tree (thrSigF 𝔸 Fml S).R X}
    (h : FJThr a t Q (x.bind k) ct ca pp pp' pq ps σ τ) (hF : FitsAt sem τ g z')
    {Qr : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}
    {D₀ : Finset 𝔸} (hsafe : M.SafeDRev sem Qr Sp D₀ (x.bind k) ps) {b : 𝔸}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .join, b⟩ → Tree (thrSigF 𝔸 Fml S).R Zd}
    (hx : x = Tree.node ⟨.inr .join, b⟩ κ) : b ≠ a := by
  rintro rfl
  obtain ⟨Qf, p₀, hj, -⟩ := hsafe.unfold.join b _ (by rw [hx, Tree.bind_node])
  have h1 : ps.2.1.val b = some ⟨Qf⟩ := hdl_sub ⟨p₀, hj⟩
  rw [h.proof_no_hdl_s hF] at h1
  cases h1

theorem FJThr.proof_not_detach {ct : Tree (thrSigF 𝔸 Fml S).R X}
    (h : FJThr a t Q (x.bind k) ct ca pp pp' pq ps σ τ) (hF : FitsAt sem τ g z')
    {Qr : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}
    {D₀ : Finset 𝔸} (hsafe : M.SafeDRev sem Qr Sp D₀ (x.bind k) ps) {b : 𝔸}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .detach, b⟩ → Tree (thrSigF 𝔸 Fml S).R Zd}
    (hx : x = Tree.node ⟨.inr .detach, b⟩ κ) : b ≠ a := by
  rintro rfl
  obtain ⟨Qf, p₀, hj, -⟩ := hsafe.unfold.detach b _ (by rw [hx, Tree.bind_node])
  have h1 : ps.2.1.val b = some ⟨Qf⟩ := hdl_sub ⟨p₀, hj⟩
  rw [h.proof_no_hdl_s hF] at h1
  cases h1

variable {B N : Finset 𝔸} {τ' : Cfg 𝔸 S W Fml X}

theorem FJThr.proof_step_down_body
    (h : FJThr a t Q (x.bind r) (x.bind fun v => joinN a (r v)) ca pp pp' pq ps σ τ)
    (hx : Tree.ChildStops x) {D' : Finset 𝔸}
    (hsafe : M.SafeDRev sem (fun _ => Set.univ) (fun _ => ∅) D' (x.bind r) ps)
    (hF : FitsAt sem τ g z') {s : 𝔸} (hs : Step M sem τ g s B N τ') (hsa : s ≠ a) (haB : a ∉ B)
    (hd : Disjoint B D') (hret : ∀ v, x = Tree.ret v → s ≠ t) :
    ∃ (σ' : Cfg 𝔸 S W Fml X) (z : Part 𝔸 W Fml) (x' : Tree (thrSigF 𝔸 Fml S).R Zd)
      (pp₁ pp₁' ps₁ : Part 𝔸 W Fml), FitsAt sem σ g z ∧ z.1 = z'.1 ∧ Step M sem σ g s B N σ' ∧
        FJThr a t Q (x'.bind r) (x'.bind fun v => joinN a (r v)) ca pp₁ pp₁' pq ps₁ σ' τ' ∧
        Tree.ChildStops x' ∧
        M.SafeDRev sem (fun _ => Set.univ) (fun _ => ∅) (D' ∪ N ∪ supp z.1) (x'.bind r) ps₁ := by
  by_cases hst : s = t
  · rw [hst] at hs
    have step : ∀ (hnr : ∀ v, x ≠ Tree.ret v)
        (hns : ∀ κ, x ≠ Tree.node ⟨.inr .stop, PUnit.unit⟩ κ),
        ∃ (σ' : Cfg 𝔸 S W Fml X) (z : Part 𝔸 W Fml) (x' : Tree (thrSigF 𝔸 Fml S).R Zd)
          (pp₁ pp₁' ps₁ : Part 𝔸 W Fml), FitsAt sem σ g z ∧ z.1 = z'.1 ∧
            Step M sem σ g s B N σ' ∧
            FJThr a t Q (x'.bind r) (x'.bind fun v => joinN a (r v)) ca pp₁ pp₁' pq ps₁ σ' τ' ∧
            Tree.ChildStops x' ∧
            M.SafeDRev sem (fun _ => Set.univ) (fun _ => ∅) (D' ∪ N ∪ supp z.1) (x'.bind r)
              ps₁ := by
      intro hnr hns
      obtain ⟨σ', α, κ, b, pp₁, pp₁', ps₁, z, hxe, hFσ, ez, hstepσ, hM', hsafe'⟩ :=
        h.step_par_down hx hnr hns hF hs haB hsafe hd
      rw [hst]
      exact ⟨σ', z, κ b, pp₁, pp₁', ps₁, hFσ, ez, hstepσ, hM', (hxe ▸ hx).sub b,
        hsafe'.weaken Finset.subset_union_left (fun _ _ _ => subset_rfl)
          (fun _ _ _ => subset_rfl)⟩
    rcases Tree.cases x with rfl | ⟨v, rfl⟩ | ⟨α, κ, rfl⟩
    · exact step (fun v => Tree.bot_ne_ret v) (fun κ => Tree.bot_ne_node _ κ)
    · exact (hret v rfl hst).elim
    · have hnr : ∀ v, Tree.node α κ ≠ Tree.ret v := fun v e => Tree.ret_ne_node _ _ _ e.symm
      by_cases hns : ∀ κ', Tree.node α κ ≠ Tree.node ⟨.inr .stop, PUnit.unit⟩ κ'
      · exact step hnr hns
      · obtain ⟨κ', e⟩ := not_forall_not.1 hns
        have h1 := hsafe.unfold.stop _ (by rw [e, Tree.bind_node])
        exact absurd h1 (Set.notMem_empty _)
  · obtain ⟨σ', z, hFσ, ez, hstepσ, hM'⟩ := h.step_other_down hF hs hst hsa haB
    exact ⟨σ', z, x, pp, pp', ps, hFσ, ez, hstepσ, hM', hx,
      hsafe.weaken (Finset.subset_union_left.trans Finset.subset_union_left)
        (fun _ _ _ => subset_rfl) (fun _ _ _ => subset_rfl)⟩

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
theorem FJThr.proof_bot_down
    (h : FJThr a t Q (x.bind k) (x.bind k') ca pp pp' pq ps σ τ) (hk : ∀ v, k' v ≠ ⊥) {s : 𝔸}
    {p₁ : Part 𝔸 W Fml} (hs : τ.pool.val s = some (⊥, p₁)) (hsa : s ≠ a) : σ.AtBot := by
  by_cases hst : s = t
  · rw [hst] at hs
    have e := (Prod.mk.inj (Option.some.inj (h.thr_t.symm.trans hs))).1
    rcases Tree.cases x with rfl | ⟨v, rfl⟩ | ⟨α, κ, rfl⟩
    · exact ⟨t, ps, by rw [h.thr_s, Tree.bot_bind]⟩
    · rw [Tree.ret_bind] at e
      exact (hk v e).elim
    · rw [Tree.bind_node] at e
      exact (Tree.bot_ne_node _ _ e.symm).elim
  · exact ⟨s, p₁, (h.fj.thr s hst hsa).symm.trans hs⟩

end Body

section Sim

variable {t : 𝔸} {Q : Fml}
  {κs : (thrSigF 𝔸 Fml S).R ⟨.inr .stop, PUnit.unit⟩ → Tree (thrSigF 𝔸 Fml S).R X}
  {Zd : Type u} {r : Zd → Tree (thrSigF 𝔸 Fml S).R X}

theorem proof_fs_isim (hfr : ∀ q B N l acc q', E.move q B N l acc q' → l.made ⊆ B) :
    (sys M sem E).ISim (sys M sem E) (FSRel M sem E t Q κs r) where
  step n u w u' hR hstep := by
    cases hR with
    | @run D D' σ τ q a pp pp' pq ps x hD haD hM hx hsafe =>
      cases hstep with
      | @mk _ _ τ₁ _ s B N z' hF hs hd =>
        have haB : a ∉ B := fun h' =>
          Finset.disjoint_left.1 hd h' (Finset.mem_union_left _ haD)
        have hdB : Disjoint B D' := hd.mono_right (hD.trans Finset.subset_union_left)
        have haD' : a ∈ D ∪ N ∪ supp z'.1 :=
          Finset.mem_union_left _ (Finset.mem_union_left _ haD)
        by_cases hsa : s = a
        · rw [hsa] at hs
          obtain ⟨rfl, rfl, -, rfl⟩ := hs.stop_inv hM.thr_a hM.fj.th_a hM.fj.tok_a
          exact Or.inr ⟨1, by decide, FSRel.stopped
            (hD.trans (Finset.subset_union_left.trans Finset.subset_union_left)) haD' hM hx
            hsafe⟩
        · obtain ⟨σ', z, x', pp₁, pp₁', ps₁, hFσ, ez, hstepσ, hM', hx', hsafe'⟩ :=
            hM.proof_step_down_body hx hsafe hF hs hsa haB hdB (fun v hv hst => by
              rw [hst] at hs
              have ht : τ.pool.val t = some (joinN a (r v), pp') := by
                rw [hM.thr_t, hv, Tree.ret_bind]
              obtain ⟨pq₁, p', T', -, -, hact, -⟩ := hs.join_inv ht
              obtain ⟨Q', p₀, -, ha₁, -, -⟩ := hact.join_inv
              rw [hM.fj.th_a] at ha₁
              cases (Prod.mk.inj (Option.some.inj ha₁)).2)
          refine Or.inl ⟨2, _, _, EStep.mk hFσ hstepσ ?_, Relation.ReflTransGen.refl,
            FSRel.run ?_ haD' hM' hx' hsafe'⟩
          · rw [ez]
            exact hd.mono_right (Finset.union_subset_union_left hD)
          · rw [ez]
            exact names_step_sub hD
    | @stopped D D' σ τ q a pp pp' pq ps x hD haD hM hx hsafe =>
      cases hstep with
      | @mk _ _ ρ₁ _ s B N z hF hs hd =>
        obtain ⟨z₁, z', -, -, hFτ, e', r'⟩ := hM.fits_stopped hF
        have haB : a ∉ B := fun h' =>
          Finset.disjoint_left.1 hd h' (Finset.mem_union_left _ haD)
        have hdB : Disjoint B D' := hd.mono_right (hD.trans Finset.subset_union_left)
        have haD' : a ∈ D ∪ N ∪ supp z.1 :=
          Finset.mem_union_left _ (Finset.mem_union_left _ haD)
        have hsa : s ≠ a := fun e => by
          have h1 := hs.mem_pool
          rw [e, FMap.mem_dom_iff,
            show (τ.stopThr a Q pq).pool.val a = none from FMap.val_erase_self _ _] at h1
          obtain ⟨_, h2⟩ := h1
          cases h2
        by_cases hj : s = t ∧ ∃ v, x = Tree.ret v
        · obtain ⟨rfl, v, rfl⟩ := hj
          have ht : (τ.stopThr a Q pq).pool.val s = some (joinN a (r v), pp') := by
            have h1 := (FMap.val_erase_of_ne _ hM.ne.symm).trans hM.thr_t
            rwa [Tree.ret_bind] at h1
          have e := Step.joinN_eq hM.hd (join_comm hM.split) hs ht (FMap.val_insert_self _ _ _)
          have e2 := hM.stopThr_ahead
          rw [Tree.ret_bind] at e2
          refine Or.inr ⟨0, by decide, FSRel.done
            (hD.trans (Finset.subset_union_left.trans Finset.subset_union_left)) ?_⟩
          show (σ, q) = (ρ₁, q)
          rw [e, e2]
        · have hret : ∀ v, x = Tree.ret v → s ≠ t := fun v hv hst => hj ⟨hst, v, hv⟩
          have hthr : ∀ {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml},
              (τ.stopThr a Q pq).pool.val s = some (c, p) → τ.pool.val s = some (c, p) :=
            fun hp => (FMap.val_erase_of_ne _ hsa).symm.trans hp
          have hnj : ∀ (b : 𝔸) κ (p p₀ : Part 𝔸 W Fml) (Q' : Fml),
              (τ.stopThr a Q pq).pool.val s = some (Tree.node ⟨.inr .join, b⟩ κ, p) →
              Join p₀ (hdl W b Q') p → b ≠ a := by
            intro b κ p p₀ Q' hp hjn
            have hp' := hthr hp
            by_cases hst : s = t
            · rw [hst, hM.thr_t] at hp'
              obtain ⟨e, -⟩ := Prod.mk.inj (Option.some.inj hp')
              obtain ⟨κ₁, e₁, -⟩ := Tree.bind_eq_node (fun v hv => hret v hv hst) e
              exact hM.proof_not_join hFτ hsafe e₁
            · rintro rfl
              have h1 : p.2.1.val b = some ⟨Q'⟩ := hdl_sub ⟨p₀, hjn⟩
              rw [hM.no_hdl hFτ hp' hst] at h1
              cases h1
          have hnd : ∀ (b : 𝔸) κ (p p₀ : Part 𝔸 W Fml) (Q' : Fml),
              (τ.stopThr a Q pq).pool.val s = some (Tree.node ⟨.inr .detach, b⟩ κ, p) →
              Join p₀ (hdl W b Q') p → b ≠ a := by
            intro b κ p p₀ Q' hp hjn
            have hp' := hthr hp
            by_cases hst : s = t
            · rw [hst, hM.thr_t] at hp'
              obtain ⟨e, -⟩ := Prod.mk.inj (Option.some.inj hp')
              obtain ⟨κ₁, e₁, -⟩ := Tree.bind_eq_node (fun v hv => hret v hv hst) e
              exact hM.proof_not_detach hFτ hsafe e₁
            · rintro rfl
              have h1 : p.2.1.val b = some ⟨Q'⟩ := hdl_sub ⟨p₀, hjn⟩
              rw [hM.no_hdl hFτ hp' hst] at h1
              cases h1
          obtain ⟨τ', hsτ, hU'⟩ := hs.unstop hM.unst haB hF hFτ e' r' hnj hnd
          obtain ⟨σ', z₂, x', pp₁, pp₁', ps₁, hFσ, ez, hstepσ, hM', hx', hsafe'⟩ :=
            hM.proof_step_down_body hx hsafe hFτ hsτ hsa haB hdB hret
          obtain rfl : ρ₁ = τ'.stopThr a Q pq := hU'.1
          have ez' : z₂.1 = z.1 := ez.trans e'
          refine Or.inl ⟨1, _, _, EStep.mk hFσ hstepσ ?_, Relation.ReflTransGen.refl,
            FSRel.stopped ?_ haD' hM' hx' hsafe'⟩
          · rw [ez']
            exact hd.mono_right (Finset.union_subset_union_left hD)
          · rw [ez']
            exact names_step_sub hD
    | @done u w h1 h2 =>
      obtain ⟨w', hw', hR'⟩ := (fewer_sim (M := M) (sem := sem) (E := E)).step u w u' ⟨h1, h2⟩
        hstep
      exact Or.inl ⟨0, w', w', hw', Relation.ReflTransGen.refl, FSRel.done hR'.1 hR'.2⟩
  move n u w acc u' hR hmove := by
    cases hR with
    | @run D D' σ τ q a pp pp' pq ps x hD haD hM hx hsafe =>
      cases hmove with
      | @mk _ _ τ₁ _ q' B N l z' hF hmE hmv hfit' hd =>
        obtain ⟨z, hFσ, ez, -, -⟩ := hM.fits_down hF
        obtain ⟨σ₁, hmvσ, hM'⟩ := hM.move_down hF hmv
        obtain ⟨z₂', hF₂'⟩ := hfit'
        obtain ⟨z₂, hF₂, -⟩ := hM'.fits_down hF₂'
        refine ⟨2, acc, _, EMove.mk hFσ hmE hmvσ ⟨z₂, hF₂⟩ (by
          rw [ez]
          exact hd.mono_right (Finset.union_subset_union_left hD)), id, FSRel.run ?_
          (Finset.mem_union_left _ (Finset.mem_union_left _ haD)) hM' hx (hsafe.weaken
            (Finset.subset_union_left.trans Finset.subset_union_left)
            (fun _ _ _ => subset_rfl) (fun _ _ _ => subset_rfl))⟩
        rw [ez]
        exact names_step_sub hD
    | @stopped D D' σ τ q a pp pp' pq ps x hD haD hM hx hsafe =>
      cases hmove with
      | @mk _ _ ρ₁ _ q' B N l z hF hmE hmv hfit' hd =>
        obtain ⟨z₁, z', hFσ, e₁, hFτ, e', r'⟩ := hM.fits_stopped hF
        have ht : (τ.stopThr a Q pq).pool.val t = some (x.bind fun v => joinN a (r v), pp') :=
          (FMap.val_erase_of_ne _ hM.ne.symm).trans hM.thr_t
        obtain ⟨x₁, hx₁⟩ := hF.join_env (join_comm (join_emp (E.part q))) ht
        have hg : (E.part q).2.1.val a = none := no_hdl_of_join (join_comm hx₁) hM.hd
        have hmade : a ∉ l.made := fun h' => Finset.disjoint_left.1 hd
          (hfr _ _ _ _ _ _ hmE h') (Finset.mem_union_left _ haD)
        obtain ⟨τ₁, hmvτ, hU'⟩ := hmv.unstop hM.unst hg hmade
        obtain ⟨σ₁, hmvσ, hM'⟩ := hM.move_down hFτ hmvτ
        obtain rfl : ρ₁ = τ₁.stopThr a Q pq := hU'.1
        obtain ⟨z₂, hF₂⟩ := hfit'
        obtain ⟨z₃, -, hF₃, -, -, -, -⟩ := hM'.fits_stopped hF₂
        refine ⟨1, acc, _, EMove.mk hFσ hmE hmvσ ⟨z₃, hF₃⟩ (by
          rw [e₁]
          exact hd.mono_right (Finset.union_subset_union_left hD)), id, FSRel.stopped ?_
          (Finset.mem_union_left _ (Finset.mem_union_left _ haD)) hM' hx (hsafe.weaken
            (Finset.subset_union_left.trans Finset.subset_union_left)
            (fun _ _ _ => subset_rfl) (fun _ _ _ => subset_rfl))⟩
        rw [e₁]
        exact names_step_sub hD
    | @done u w h1 h2 =>
      obtain ⟨b', w', hw', hb, hR'⟩ := (fewer_sim (M := M) (sem := sem) (E := E)).move u w acc u'
        ⟨h1, h2⟩ hmove
      exact ⟨0, b', w', hw', hb, FSRel.done hR'.1 hR'.2⟩
  bot n u w hR hb := by
    cases hR with
    | @run D D' σ τ q a pp pp' pq ps x hD haD hM hx hsafe =>
      obtain ⟨s, p₁, hs⟩ := hb
      by_cases hsa : s = a
      · rw [hsa] at hs
        exact (Tree.bot_ne_node _ _
          (Prod.mk.inj (Option.some.inj (hM.thr_a.symm.trans hs))).1.symm).elim
      · exact ⟨_, Relation.ReflTransGen.refl, hM.proof_bot_down (fun v e => Tree.bot_ne_node _ _ e.symm) hs hsa⟩
    | @stopped D D' σ τ q a pp pp' pq ps x hD haD hM hx hsafe =>
      obtain ⟨s, p₁, hs⟩ := hb
      have hsa : s ≠ a := by
        rintro rfl
        rw [show (τ.stopThr s Q pq).pool.val s = none from FMap.val_erase_self _ _] at hs
        cases hs
      exact ⟨_, Relation.ReflTransGen.refl,
        hM.proof_bot_down (fun v e => Tree.bot_ne_node _ _ e.symm)
          ((FMap.val_erase_of_ne _ hsa).symm.trans hs) hsa⟩
    | @done u w h1 h2 =>
      refine ⟨w, Relation.ReflTransGen.refl, ?_⟩
      show w.2.1.AtBot
      rw [h2]
      exact hb

theorem FSRel.proof_same {n : ℕ} {u w : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}
    (h : FSRel M sem E t Q κs r n u w) :
    w.2.2 = u.2.2 ∧ (u.2.1.pool.dom = ∅ → w.2.1 = u.2.1) := by
  cases h with
  | run hD haD hM hx hsafe =>
    exact ⟨rfl, fun he => (Finset.notMem_empty t
      (Eq.mp (congrArg (t ∈ ·) he) (FMap.mem_dom_of_eq_some hM.thr_t))).elim⟩
  | stopped hD haD hM hx hsafe =>
    exact ⟨rfl, fun he => (Finset.notMem_empty t
      (Eq.mp (congrArg (t ∈ ·) he) (FMap.mem_dom_of_eq_some
        ((FMap.val_erase_of_ne _ hM.ne.symm).trans hM.thr_t)))).elim⟩
  | done h1 h2 => exact ⟨by rw [h2], fun _ => by rw [h2]⟩

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
theorem FJThr.proof_mid_ret {a : 𝔸} {pp pp' pq ps : Part 𝔸 W Fml} {σ τ : Cfg 𝔸 S W Fml X} {v : Zd}
    (h : FJThr a t Q ((Tree.ret v : Tree (thrSigF 𝔸 Fml S).R Zd).bind r)
      ((Tree.ret v : Tree (thrSigF 𝔸 Fml S).R Zd).bind fun v => joinN a (r v)) (stopN κs)
      pp pp' pq ps σ τ) :
    FJMid a t Q κs (r v) pp pp' (Tree.ret PUnit.unit : Tree (thrSigF 𝔸 Fml S).R PUnit.{u + 1})
      pq ps σ τ := by
  rw [Tree.ret_bind, Tree.ret_bind] at h
  show FJThr a t Q (Tree.bind (Tree.ret PUnit.unit) fun _ => r v) (joinN a (r v))
    (Tree.bind (Tree.ret PUnit.unit) fun _ => stopN κs) pp pp' pq ps σ τ
  rw [Tree.ret_bind, Tree.ret_bind]
  exact h

theorem proof_bf_isim [MulAction (FinPerm 𝔸) E.Q] (hW : NomSepAlg.W1 𝔸 W) :
    (sys M sem E).ISim (sys M sem E) (BFRel M sem E t Q κs r) where
  step n u w u' hR hstep := by
    cases hR with
    | @run D D' σ τ q a pp pp' pq ps x hD haD hM hx hsafe hpq hK hfit =>
      have hK' := Known.step hW (s := (D, σ, q)) hK hstep
      cases hstep with
      | @mk _ _ σ₁ _ s B N z hF hs hd =>
        obtain ⟨z', hFτ⟩ := hfit
        obtain ⟨z₀, hF₀, ez, er, haz⟩ := hM.fits_down hFτ
        obtain rfl : z = z₀ := hF.prod.func hF₀.prod
        have haB : a ∉ B := fun h' =>
          Finset.disjoint_left.1 hd h' (Finset.mem_union_left _ haD)
        have hdB : Disjoint B D := hd.mono_right Finset.subset_union_left
        have hdis : Disjoint B (D' ∪ supp z'.1) := by
          rw [← ez]
          exact hd.mono_right (Finset.union_subset_union_left hD)
        have hsub : D' ∪ N ∪ supp z'.1 ⊆ D ∪ N ∪ supp z.1 := by
          rw [← ez]
          exact names_step_sub hD
        have haD' : a ∈ D ∪ N ∪ supp z.1 :=
          Finset.mem_union_left _ (Finset.mem_union_left _ haD)
        have hDN : D ⊆ D ∪ N ∪ supp z.1 :=
          Finset.subset_union_left.trans Finset.subset_union_left
        by_cases hst : s = t
        · rw [hst] at hs
          have step : ∀ (hnr : ∀ v, x ≠ Tree.ret v)
              (hns : ∀ κ, x ≠ Tree.node ⟨.inr .stop, PUnit.unit⟩ κ),
              (∃ m w₁ w', (sys M sem E).step (D', τ, q) w₁ ∧ (sys M sem E).SReach w₁ w' ∧
                BFRel M sem E t Q κs r m (D ∪ N ∪ supp z.1, σ₁, q) w') ∨
              ∃ m, m < 0 ∧ BFRel M sem E t Q κs r m (D ∪ N ∪ supp z.1, σ₁, q) (D', τ, q) := by
            intro hnr hns
            obtain ⟨τ', α, κ, b, pp₁, pp₁', ps₁, hxe, hstepτ, hM', hsafe'⟩ :=
              hM.step_par_up hx hnr hns hFτ hs haB hsafe hdB
            exact Or.inl ⟨0, _, _, EStep.mk hFτ hstepτ hdis, Relation.ReflTransGen.refl,
              BFRel.run hsub haD' hM' ((hxe ▸ hx).sub b)
                (hsafe'.weaken (Finset.subset_union_left (s₂ := supp (𝔸 := 𝔸) z.1))
                  (fun _ _ _ => subset_rfl) (fun _ _ _ => subset_rfl))
                hpq hK' (hstepτ.fits ⟨z', hFτ⟩)⟩
          rcases Tree.cases x with rfl | ⟨v, rfl⟩ | ⟨α, κ, rfl⟩
          · exact step (fun v => Tree.bot_ne_ret v) (fun κ => Tree.bot_ne_node _ κ)
          · have hM₀ := hM.proof_mid_ret
            obtain ⟨v₁, D'', e1, e2, hD''⟩ := hM₀.finish (M := M) (E := E) (q := q) hFτ hpq D'
            rw [← ez] at hD''
            have hps : supp (𝔸 := 𝔸) pq ⊆ D := by
              have h1 := (Cfg.supports_thr hK.pool hM.thr_s).2.2
              rw [part_W1 hW _ _ _ hM.split] at h1
              exact Finset.subset_union_left.trans h1
            have hD₃ : D'' ⊆ D ∪ supp z.1 := by
              intro b hb
              have h1 := hD'' hb
              simp only [Finset.mem_union] at h1 ⊢
              rcases h1 with (h1 | h1) | h1
              · exact Or.inl (hD h1)
              · exact Or.inr h1
              · exact Or.inl (hps h1)
            have e3 := EStep.mk (D := D'') hF hs
              (hd.mono_right (Finset.union_subset hD₃ Finset.subset_union_right))
            refine Or.inl ⟨0, v₁, _, e1, (Relation.ReflTransGen.single e2).tail e3,
              BFRel.done ?_ rfl⟩
            intro b hb
            simp only [Finset.mem_union] at hb ⊢
            rcases hb with (h1 | h1) | h1
            · rcases Finset.mem_union.1 (hD₃ h1) with h1 | h1
              · exact Or.inl (Or.inl h1)
              · exact Or.inr h1
            · exact Or.inl (Or.inr h1)
            · exact Or.inr h1
          · have hnr : ∀ v, Tree.node α κ ≠ Tree.ret v := fun v e =>
              Tree.ret_ne_node _ _ _ e.symm
            by_cases hns : ∀ κ', Tree.node α κ ≠ Tree.node ⟨.inr .stop, PUnit.unit⟩ κ'
            · exact step hnr hns
            · obtain ⟨κ', e⟩ := not_forall_not.1 hns
              have h1 := hsafe.unfold.stop _ (by rw [e, Tree.bind_node])
              exact absurd h1 (Set.notMem_empty _)
        · obtain ⟨τ', hstepτ, hM'⟩ := hM.step_other_up hFτ hs hst haB
          exact Or.inl ⟨0, _, _, EStep.mk hFτ hstepτ hdis, Relation.ReflTransGen.refl,
            BFRel.run hsub haD' hM' hx
              (hsafe.weaken hDN (fun _ _ _ => subset_rfl) (fun _ _ _ => subset_rfl))
              hpq hK' (hstepτ.fits ⟨z', hFτ⟩)⟩
    | @done u w h1 h2 =>
      obtain ⟨w', hw', hR'⟩ := (fewer_sim (M := M) (sem := sem) (E := E)).step u w u' ⟨h1, h2⟩
        hstep
      exact Or.inl ⟨0, w', w', hw', Relation.ReflTransGen.refl, BFRel.done hR'.1 hR'.2⟩
  move n u w acc u' hR hmove := by
    cases hR with
    | @run D D' σ τ q a pp pp' pq ps x hD haD hM hx hsafe hpq hK hfit =>
      have hK' := Known.move (s := (D, σ, q)) hK hmove
      cases hmove with
      | @mk _ _ σ₁ _ q' B N l z hF hmE hmv hfit' hd =>
        obtain ⟨z', hFτ⟩ := hfit
        obtain ⟨z₀, hF₀, ez, er, haz⟩ := hM.fits_down hFτ
        obtain rfl : z = z₀ := hF.prod.func hF₀.prod
        have hmade : a ∉ l.made := fun h' => Finset.disjoint_left.1 hd
          (hK.env.fresh _ _ _ _ _ _ hmE h') (Finset.mem_union_left _ haD)
        obtain ⟨τ₁, hmvτ, hM'⟩ := hM.move_up hFτ hmv hmade
        obtain ⟨z₂, hF₂⟩ := hfit'
        obtain ⟨z₂', hF₂', -⟩ := hM'.fits_up hF₂ (hmv.no_run hF hF₂.prod haz hmade)
        have hDN : D ⊆ D ∪ N ∪ supp z.1 :=
          Finset.subset_union_left.trans Finset.subset_union_left
        refine ⟨0, acc, _, EMove.mk hFτ hmE hmvτ ⟨z₂', hF₂'⟩ (by
          rw [← ez]
          exact hd.mono_right (Finset.union_subset_union_left hD)), id, BFRel.run ?_
          (Finset.mem_union_left _ (Finset.mem_union_left _ haD)) hM' hx
          (hsafe.weaken hDN (fun _ _ _ => subset_rfl) (fun _ _ _ => subset_rfl))
          hpq hK' ⟨z₂', hF₂'⟩⟩
        rw [← ez]
        exact names_step_sub hD
    | @done u w h1 h2 =>
      obtain ⟨b', w', hw', hb, hR'⟩ := (fewer_sim (M := M) (sem := sem) (E := E)).move u w acc u'
        ⟨h1, h2⟩ hmove
      exact ⟨0, b', w', hw', hb, BFRel.done hR'.1 hR'.2⟩
  bot n u w hR hb := by
    cases hR with
    | @run D D' σ τ q a pp pp' pq ps x hD haD hM hx hsafe hpq hK hfit =>
      obtain ⟨s, p₁, hs⟩ := hb
      by_cases hst : s = t
      · rw [hst] at hs
        have e := (Prod.mk.inj (Option.some.inj (hM.thr_s.symm.trans hs))).1
        rcases Tree.cases x with rfl | ⟨v, rfl⟩ | ⟨α, κ, rfl⟩
        · exact ⟨_, Relation.ReflTransGen.refl, t, pp', by rw [hM.thr_t, Tree.bot_bind]⟩
        · obtain ⟨z', hFτ⟩ := hfit
          obtain ⟨v₁, D'', e1, e2, -⟩ :=
            hM.proof_mid_ret.finish (M := M) (E := E) (q := q) hFτ hpq D'
          exact ⟨_, (Relation.ReflTransGen.single e1).tail e2, t, p₁, hs⟩
        · rw [Tree.bind_node] at e
          exact (Tree.bot_ne_node _ _ e.symm).elim
      · have hsa' : s ≠ a := fun e => by
          rw [e, hM.fj.no_a] at hs
          cases hs
        exact ⟨_, Relation.ReflTransGen.refl, s, p₁, (hM.fj.thr s hst hsa').trans hs⟩
    | @done u w h1 h2 =>
      refine ⟨w, Relation.ReflTransGen.refl, ?_⟩
      show w.2.1.AtBot
      rw [h2]
      exact hb

theorem BFRel.proof_same [MulAction (FinPerm 𝔸) E.Q] {n : ℕ}
    {u w : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} (h : BFRel M sem E t Q κs r n u w) :
    w.2.2 = u.2.2 ∧ (u.2.1.pool.dom = ∅ → w.2.1 = u.2.1) := by
  cases h with
  | run hD haD hM hx hsafe hpq hK hfit =>
    exact ⟨rfl, fun he => (Finset.notMem_empty t
      (Eq.mp (congrArg (t ∈ ·) he) (FMap.mem_dom_of_eq_some hM.thr_s))).elim⟩
  | done h1 h2 => exact ⟨by rw [h2], fun _ => by rw [h2]⟩

end Sim

section Law

variable [MulAction (FinPerm 𝔸) E.Q] {t : 𝔸} {P Q : Fml}
  {κs : (thrSigF 𝔸 Fml S).R ⟨.inr .stop, PUnit.unit⟩ → Tree (thrSigF 𝔸 Fml S).R X}
  {Zc Zd : Type u} {c : Tree (thrSigF 𝔸 Fml S).R Zc} {d : Tree (thrSigF 𝔸 Fml S).R Zd}
  {r : Zd → Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}

theorem proof_fld_lead [Nominal 𝔸 Zc] (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant) (hI : M.NoInvent)
    (hP : ∀ a, M.PersAct a)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {D₀ : Finset 𝔸} (hd : Tree.ChildStops d) (hloc : Machine.Acts (M.LocalNode Fml) c)
    (htot : ∀ pc pp : Part 𝔸 W Fml, pc ∈ sem P → Join pc pp p →
      ∃ (lvl : Fml → ℕ) (Qc : PostT 𝔸 W Fml Zc) (Sc : PostP 𝔸 W Fml) (m : WithTop ℕ)
        (O : Finset ℕ), M.SafeDTotRev True sem lvl Qc Sc D₀ c pc m O)
    (hs' : M.SafeDRev sem (fun _ => Set.univ) (fun _ => ∅) D₀
      (Tree.bind c fun _ => Tree.bind d r) p) :
    (sys M sem E).Lead (sys M sem E) (FLd M sem E t P Q κs c d r p D₀)
      (ShLe M sem E) where
  step u v u' hR hstep := by
    cases hR with
    | @mk D D' T tk out rest q hD hD₀ hK hG =>
      have hK' := Known.step hW (s := (D, _, q)) hK hstep
      have hG' := EStep.goodRev (s := (D, _, q)) hstep hG
      cases hstep with
      | @mk _ _ σ₁ _ s B N z hF hs hdis =>
        obtain rfl : s = t := one_thr_eq hs.mem_pool
        obtain ⟨pc, pp, pp', z₀, b, T', rfl, rfl, -, hpc, hjc, hbp, hbo, hact, hz₀, hbz, rfl⟩ :=
          hs.fork_inv (FMap.val_single_self _ _)
        obtain ⟨hbT, hjb, rfl⟩ := hact.fork_inv
        obtain rfl := hz₀.func hF.prod
        have hbt : b ≠ s := fun e => hbp (by
          rw [e]
          exact FMap.mem_dom_of_eq_some (FMap.val_single_self _ _))
        have htk : tk.val b = none := by
          cases htk : tk.val b with
          | none => rfl
          | some Q' =>
            obtain ⟨r₁, -, hr₁⟩ := hF.prod.take
              (Cfg.tok_mem_slots.2 (FMap.mem_dom_of_eq_some htk))
            rw [Cfg.part_tok_of htk] at hr₁
            exact (hbz (FMap.mem_dom_of_eq_some (runTok_sub ⟨r₁, join_comm hr₁⟩))).elim
        have hM : FJThr b s Q (Tree.bind c fun _ => Tree.bind d r)
            (Tree.bind d fun x => joinN b (r x)) (Tree.bind c fun _ => stopN κs) pp pp' pc p
            (⟨T, FMap.single s (Tree.bind c fun _ => Tree.bind d r, p), tk, out, rest⟩ :
              Cfg 𝔸 S W Fml X) _ :=
          FJThr.start (cf := Tree.node ⟨.inr .fork, (P, Q)⟩ (ffK κs c d r)) hbt hbT htk
            (FMap.not_mem_dom_iff.1 hbo) hjc hjb
        obtain ⟨lvl, Qc, Sc, m, O, hsafe⟩ := htot pc pp hpc hjc
        have hDτ : D ⊆ D ∪ {b} ∪ supp z₀.1 :=
          Finset.subset_union_left.trans Finset.subset_union_left
        have hbD : b ∈ D ∪ {b} ∪ supp z₀.1 :=
          Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_singleton_self b))
        refine ShLe.of_runsFirst (local_first hW hE hI hP hsem trivial hsafe hloc
          (fun _ => stopN κs) ((hD₀.trans hD).trans hDτ) hK' hG' hM.thr_a) fun D₁ y p' hrun => ?_
        obtain ⟨D₁', σ₁, px₁, ps₁, hD₁, hrunσ, -, hM₁, hsafe₁⟩ := hM.trun_down hrun
          (hD.trans hDτ) (hs'.weaken hD₀ (fun _ _ _ => subset_rfl) (fun _ _ _ => subset_rfl))
        have ple : PoolLe M sem E D₁ _ σ₁ q := PoolLe.of_isim (proof_fs_isim hK.env.fresh)
          (fun _ _ _ h => h.proof_same) (FSRel.run (Finset.Subset.refl D₁) (hrun.names hbD) hM₁ hd
            (hsafe₁.weaken hD₁ (fun _ _ _ => subset_rfl) (fun _ _ _ => subset_rfl)))
        exact ((ShLe.of_poolLe ple).fewer hD₁).of_reach hrunσ.srun.reach
  move u v acc u' hR hmove := by
    cases hR with
    | @mk D D' T tk out rest q hD hD₀ hK hG =>
      have hK' := Known.move (s := (D, _, q)) hK hmove
      have hG' := EMove.goodRev (s := (D, _, q)) hmove hG
      obtain ⟨D₁, D₁', T₁, tk₁, out₁, q₁, rfl, hDD, hsub, -, hmv⟩ :=
        EMove.one_tbl (f := id) (Inv := fun _ => True)
          (c' := Tree.bind c fun _ => Tree.bind d r) (p' := p)
          (fun _ => rfl) (fun _ _ _ _ _ _ _ _ h => ⟨trivial, h⟩)
          (fun T tk out rest g z _ hF => ⟨z, (prel_one T t _ _ p tk out rest).fitsAt hF, rfl⟩)
          hD trivial hmove
      exact ⟨acc, _, hmv, id, FLd.mk hsub (hD₀.trans (sys_move_mono hmv)) hK' hG'⟩
  bot u v hR hb := by
    cases hR with
    | mk hD hD₀ hK hG => exact one_not_atBot hb

theorem FLd.proof_same {D₀ : Finset 𝔸} {u v : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}
    (h : FLd M sem E t P Q κs c d r p D₀ u v) :
    v.2.2 = u.2.2 ∧ (u.2.1.pool.dom = ∅ → v.2.1 = u.2.1) := by
  cases h with
  | mk hD hD₀ hK hG => exact ⟨rfl, fun he => absurd he (Finset.singleton_ne_empty t)⟩

theorem LeSRev.proof_fork_first [Nominal 𝔸 Zc] (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hI : M.NoInvent) (hP : ∀ a, M.PersAct a)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {D : Finset 𝔸} (hd : Tree.ChildStops d) (hloc : Machine.Acts (M.LocalNode Fml) c)
    (htot : ∀ pc pp : Part 𝔸 W Fml, pc ∈ sem P → Join pc pp p →
      ∃ (lvl : Fml → ℕ) (Qc : PostT 𝔸 W Fml Zc) (Sc : PostP 𝔸 W Fml) (m : WithTop ℕ)
        (O : Finset ℕ), M.SafeDTotRev True sem lvl Qc Sc D c pc m O)
    (hs : M.SafeDRev sem (fun _ => Set.univ) (fun _ => ∅) D
      (Tree.node ⟨.inr .fork, (P, Q)⟩ (ffK κs c d r)) p)
    (hs' : M.SafeDRev sem (fun _ => Set.univ) (fun _ => ∅) D
      (Tree.bind c fun _ => Tree.bind d r) p) :
    LeSRev M sem (fun _ => ∅) D (Tree.node ⟨.inr .fork, (P, Q)⟩ (ffK κs c d r))
      (Tree.bind c fun _ => Tree.bind d r) p := by
  refine ⟨hs, hs', showsLeS_iff.2 fun E _ D₁ q t T o hD hSt hSp hF => ?_⟩
  have hKL := hSt.known (c := Tree.node ⟨.inr .fork, (P, Q)⟩ (ffK κs c d r))
    (hs.supports.mono (Finset.coe_subset.2 hD))
  have hKR := hSt.known (c := Tree.bind c fun _ => Tree.bind d r)
    (hs'.supports.mono (Finset.coe_subset.2 hD))
  exact ShLe.poolLe hE hsem (ShLe.of_lead (proof_fld_lead hW hE hI hP hsem hd hloc htot hs')
    (fun _ _ h => h.proof_same) (fun _ _ h => h)
    (FLd.mk (Finset.Subset.refl D₁) hD hKL (good_one_of_safeDRev hs hD hSp hF))) hKR

theorem LeSRev.proof_first_fork [Nominal 𝔸 Zc] (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hI : M.NoInvent) (hP : ∀ a, M.PersAct a)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {D : Finset 𝔸} (hd : Tree.ChildStops d) (hloc : Machine.Acts (M.LocalNode Fml) c)
    (htot : ∀ pc pp : Part 𝔸 W Fml, pc ∈ sem P → Join pc pp p →
      ∃ (lvl : Fml → ℕ) (Qc : PostT 𝔸 W Fml Zc) (Sc : PostP 𝔸 W Fml) (m : WithTop ℕ)
        (O : Finset ℕ), M.SafeDTotRev True sem lvl Qc Sc D c pc m O)
    (hs : M.SafeDRev sem (fun _ => Set.univ) (fun _ => ∅) D
      (Tree.node ⟨.inr .fork, (P, Q)⟩ (ffK κs c d r)) p)
    (hs' : M.SafeDRev sem (fun _ => Set.univ) (fun _ => ∅) D
      (Tree.bind c fun _ => Tree.bind d r) p) :
    LeSRev M sem (fun _ => ∅) D (Tree.bind c fun _ => Tree.bind d r)
      (Tree.node ⟨.inr .fork, (P, Q)⟩ (ffK κs c d r)) p := by
  refine ⟨hs', hs, showsLeS_iff.2 fun E _ D₁ q t T o hD hSt hSp hF => ?_⟩
  have hKL := hSt.known (c := Tree.node ⟨.inr .fork, (P, Q)⟩ (ffK κs c d r))
    (hs.supports.mono (Finset.coe_subset.2 hD))
  have hKR := hSt.known (c := Tree.bind c fun _ => Tree.bind d r)
    (hs'.supports.mono (Finset.coe_subset.2 hD))
  obtain ⟨z, hFz⟩ := (fits_one_iff (c' := Tree.node ⟨.inr .fork, (P, Q)⟩ (ffK κs c d r))).1 hF
  obtain ⟨hPr, pc, pp, hpc, hsplit, hch⟩ := hs.unfold.fork P Q _ rfl
  obtain ⟨lvl, Qc, Sc, m, O, hsafe⟩ := htot pc pp hpc hsplit
  have hz1 : supp z.1 ⊆ D₁ := hKL.whole_sub hsem hFz
  refine ShLe.poolLe hE hsem (ShLe.of_runsFirst (local_first hW hE hI hP hsem trivial
    (Machine.SafeDTotRev.frame hsafe hsplit) hloc (fun _ => Tree.bind d r) hD hKR
    (good_one_of_safeDRev hs' hD hSp hF) (FMap.val_single_self _ _)) fun D₂ y p' hrun => ?_) hKL
  have hK₂ := Known.reach hW hrun.srun.reach hKR
  obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset
    (D₂ ∪ supp z.1 ∪ T.th.dom ∪ z.2.1.dom ∪ z.2.2.2.dom ∪ {t})
  simp only [Finset.mem_union, Finset.mem_singleton, not_or] at ha
  obtain ⟨⟨⟨⟨⟨haD₂, haz1⟩, haT⟩, hah⟩, har⟩, hat⟩ := ha
  have hD₁₂ : D₁ ⊆ D₂ := hrun.names
  have haD : a ∉ D₁ := fun h => haD₂ (hD₁₂ h)
  have hTa : T.th.val a = none := FMap.not_mem_dom_iff.1 haT
  have ht₀ : (Cfg.one T t (Tree.node ⟨.inr .fork, (P, Q)⟩ (ffK κs c d r)) p o :
      Cfg 𝔸 S W Fml X).pool.val t = some (Tree.node ⟨.inr .fork, (P, Q)⟩ (ffK κs c d r), p) :=
    FMap.val_single_self _ _
  obtain ⟨e₀, -, hpe⟩ := hFz.prod.take (Cfg.thr_mem_slots.2 (FMap.mem_dom_of_eq_some ht₀))
  rw [Cfg.part_thr_of ht₀] at hpe
  have hpa : a ∉ pp.2.1.dom := FMap.not_mem_dom_iff.2
    (hdl_none_of_sub (Sub.trans ⟨pc, hsplit⟩ (Sub.of_join_left hpe)) (FMap.not_mem_dom_iff.1 hah))
  obtain ⟨pp', hpp'⟩ : ∃ pp', Join pp (hdl W a Q) pp' := ⟨_, join_hdl_of_not_mem Q hpa⟩
  have step1 := Step.fork (M := M) (sem := sem) (g := E.part q) ht₀ hPr hpc hsplit
    (show a ∉ (FMap.single t _).dom from FMap.not_mem_dom_iff.2 (by simp [hat]))
    (show a ∉ (FMap.empty : FMap 𝔸 (X × Part 𝔸 W Fml)).dom by simp)
    (TAct.fork a Q hTa hpp') hFz.prod har
  have e1 := EStep.mk (D := D₁) hFz step1
    (Finset.disjoint_singleton_left.2 fun h => (Finset.mem_union.1 h).elim haD haz1)
  have hDτ : D₁ ⊆ D₁ ∪ {a} ∪ supp z.1 :=
    Finset.subset_union_left.trans Finset.subset_union_left
  have haDτ : a ∈ D₁ ∪ {a} ∪ supp z.1 :=
    Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_singleton_self a))
  have hDτ' : D₁ ∪ {a} ∪ supp z.1 ⊆ insert a D₁ := by
    intro b hb
    simp only [Finset.mem_union, Finset.mem_singleton] at hb
    rcases hb with (h1 | h1) | h1
    · exact Finset.mem_insert_of_mem h1
    · exact h1 ▸ Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (hz1 h1)
  have hM : FJThr a t Q (Tree.bind c fun _ => Tree.bind d r)
      (Tree.bind d fun x => joinN a (r x)) (Tree.bind c fun _ => stopN κs) pp pp' pc p
      (Cfg.one T t (Tree.bind c fun _ => Tree.bind d r) p o) _ :=
    FJThr.start (cf := Tree.node ⟨.inr .fork, (P, Q)⟩ (ffK κs c d r)) hat hTa
      (tokOne_val_of_ne hat o) rfl hsplit hpp'
  have hcha := hch a fun h => haD (hD h)
  obtain ⟨Dτ₁, τ₁, px₁, ps₁, h3, h4, -, hreach, hM₁, hfit₁, hsa₁⟩ := hM.trun_up hrun haD₂
    hDτ hDτ' (step1.fits ⟨z, hFz⟩)
    (hcha.1.weaken (Finset.insert_subset haDτ (hD.trans hDτ)) (fun _ _ _ => subset_rfl)
      (fun _ _ _ => subset_rfl))
  have hreach' : (sys M sem E).Reach
      (D₁, Cfg.one T t (Tree.node ⟨.inr .fork, (P, Q)⟩ (ffK κs c d r)) p o, q) (Dτ₁, τ₁, q) :=
    (Sys.Reach.step e1).trans hreach
  have haτ₁ : a ∈ Dτ₁ := names_of_reach hreach haDτ
  have ple : PoolLe M sem E Dτ₁ _ τ₁ q := PoolLe.of_isim (proof_bf_isim hW)
    (fun _ _ _ h => h.proof_same) (BFRel.run (Finset.Subset.refl Dτ₁) haτ₁ hM₁ hd
      ((hcha.2 pp' hpp').weaken
        (Finset.insert_subset haτ₁ ((hD.trans hD₁₂).trans h3)) (fun _ _ _ => subset_rfl)
        (fun _ _ _ => subset_rfl))
      (hsa₁.unfold.stop κs rfl) (hK₂.mono h3) hfit₁)
  exact ShLe.of_reach hreach' ((ShLe.more hW hE hsem hK₂ h3).trans (ShLe.of_poolLe ple) h3)

end Law

end Pool

end SSA
