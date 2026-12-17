module

public import Silmaril.Proofs.SSA.RunCong.ThreadLaws.Swap
public import Silmaril.SSA.KrishnaswamiStageSound.Thread.PoolLawForkFirstR.Thms

/-!
Adaptations of Krishnaswami’s PoolLawForkFirst and PoolLawForkFirstR.
The sequential pool remains valid as the parent runs and the child stops.

Neel Krishnaswami, *ssa-v2*, notes/concurrent/refinement.md §4.15, row 9,
at 212a869c4e9041f8e76f2ae708ad5dfabe25f039. New Silmaril proofs, 17 December 2026.
-/

public section

universe u

namespace SSA.Pool

open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {X : Type u} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {E : Env 𝔸 W Fml X}

inductive FSRun (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : Env 𝔸 W Fml X) (t : 𝔸)
    (Q : Fml) (κs : (thrSigF 𝔸 Fml S).R ⟨.inr .stop, PUnit.unit⟩ → Tree (thrSigF 𝔸 Fml S).R X)
    {Zd : Type u} (r : Zd → Tree (thrSigF 𝔸 Fml S).R X) :
    ℕ → Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q → Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q → Prop
  /-- the child is at `stop` -/
  | run {D D' : Finset 𝔸} {σ τ : Cfg 𝔸 S W Fml X} {q : E.Q} {a : 𝔸}
      {pp pp' pq ps : Part 𝔸 W Fml} {x : Tree (thrSigF 𝔸 Fml S).R Zd} : D' ⊆ D → a ∈ D →
      FJThr a t Q (x.bind r) (x.bind fun v => joinN a (r v)) (stopN κs) pp pp' pq ps σ τ →
      Tree.ChildStops x →
      Valid M sem E (fun _ => Set.univ) (fun _ => ∅) t (D', σ, q) →
      FSRun M sem E t Q κs r 2 (D, τ, q) (D', σ, q)
  /-- the child has stopped -/
  | stopped {D D' : Finset 𝔸} {σ τ : Cfg 𝔸 S W Fml X} {q : E.Q} {a : 𝔸}
      {pp pp' pq ps : Part 𝔸 W Fml} {x : Tree (thrSigF 𝔸 Fml S).R Zd} : D' ⊆ D → a ∈ D →
      FJThr a t Q (x.bind r) (x.bind fun v => joinN a (r v)) (stopN κs) pp pp' pq ps σ τ →
      Tree.ChildStops x →
      Valid M sem E (fun _ => Set.univ) (fun _ => ∅) t (D', σ, q) →
      FSRun M sem E t Q κs r 1 (D, τ.stopThr a Q pq, q) (D', σ, q)
  /-- the parent has joined the child -/
  | done {u w : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} : w.1 ⊆ u.1 → w.2 = u.2 →
      FSRun M sem E t Q κs r 0 u w

variable {t : 𝔸} {P Q : Fml}
  {κs : (thrSigF 𝔸 Fml S).R ⟨.inr .stop, PUnit.unit⟩ → Tree (thrSigF 𝔸 Fml S).R X}
  {Zc Zd : Type u} {c : Tree (thrSigF 𝔸 Fml S).R Zc} {d : Tree (thrSigF 𝔸 Fml S).R Zd}
  {r : Zd → Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}

theorem fs_run_isim (hfr : ∀ q B N l acc q', E.move q B N l acc q' → l.made ⊆ B) :
    (sys M sem E).ISim (sys M sem E) (FSRun M sem E t Q κs r) where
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
          exact Or.inr ⟨1, by decide, FSRun.stopped
            (hD.trans (Finset.subset_union_left.trans Finset.subset_union_left)) haD' hM hx
            hsafe⟩
        · obtain ⟨σ', z, x', pp₁, pp₁', ps₁, hFσ, ez, hstepσ, hM', hx'⟩ :=
            hM.step_down_valid hx hsafe hF hs hsa haB hdB (fun v hv hst => by
              rw [hst] at hs
              have ht : τ.pool.val t = some (joinN a (r v), pp') := by
                rw [hM.thr_t, hv, Tree.ret_bind]
              obtain ⟨pq₁, p', T', -, -, hact, -⟩ := hs.join_inv ht
              obtain ⟨Q', p₀, -, ha₁, -, -⟩ := hact.join_inv
              rw [hM.fj.th_a] at ha₁
              cases (Prod.mk.inj (Option.some.inj ha₁)).2)
          have estep := EStep.mk (D := D') hFσ hstepσ (by
            rw [ez]
            exact hd.mono_right (Finset.union_subset_union_left hD))
          refine Or.inl ⟨2, _, _, estep, Relation.ReflTransGen.refl,
            FSRun.run ?_ haD' hM' hx' (hsafe.tr (Or.inl estep))⟩
          rw [ez]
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
          refine Or.inr ⟨0, by decide, FSRun.done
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
              exact hM.not_join_head hFτ (hsafe.sound.runHead hM.thr_s) e₁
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
              exact hM.not_detach_head hFτ (hsafe.sound.runHead hM.thr_s) e₁
            · rintro rfl
              have h1 : p.2.1.val b = some ⟨Q'⟩ := hdl_sub ⟨p₀, hjn⟩
              rw [hM.no_hdl hFτ hp' hst] at h1
              cases h1
          obtain ⟨τ', hsτ, hU'⟩ := hs.unstop hM.unst haB hF hFτ e' r' hnj hnd
          obtain ⟨σ', z₂, x', pp₁, pp₁', ps₁, hFσ, ez, hstepσ, hM', hx'⟩ :=
            hM.step_down_valid hx hsafe hFτ hsτ hsa haB hdB hret
          obtain rfl : ρ₁ = τ'.stopThr a Q pq := hU'.1
          have ez' : z₂.1 = z.1 := ez.trans e'
          have estep := EStep.mk (D := D') hFσ hstepσ (by
            rw [ez']
            exact hd.mono_right (Finset.union_subset_union_left hD))
          refine Or.inl ⟨1, _, _, estep, Relation.ReflTransGen.refl,
            FSRun.stopped ?_ haD' hM' hx' (hsafe.tr (Or.inl estep))⟩
          rw [ez']
          exact names_step_sub hD
    | @done u w h1 h2 =>
      obtain ⟨w', hw', hR'⟩ := (fewer_sim (M := M) (sem := sem) (E := E)).step u w u' ⟨h1, h2⟩
        hstep
      exact Or.inl ⟨0, w', w', hw', Relation.ReflTransGen.refl, FSRun.done hR'.1 hR'.2⟩
  move n u w acc u' hR hmove := by
    cases hR with
    | @run D D' σ τ q a pp pp' pq ps x hD haD hM hx hsafe =>
      cases hmove with
      | @mk _ _ τ₁ _ q' B N l z' hF hmE hmv hfit' hd =>
        obtain ⟨z, hFσ, ez, -, -⟩ := hM.fits_down hF
        obtain ⟨σ₁, hmvσ, hM'⟩ := hM.move_down hF hmv
        obtain ⟨z₂', hF₂'⟩ := hfit'
        obtain ⟨z₂, hF₂, -⟩ := hM'.fits_down hF₂'
        have mv : (sys M sem E).move (D', σ, q) acc _ := EMove.mk hFσ hmE hmvσ ⟨z₂, hF₂⟩ (by
          rw [ez]
          exact hd.mono_right (Finset.union_subset_union_left hD))
        refine ⟨2, acc, _, mv, id, FSRun.run ?_
          (Finset.mem_union_left _ (Finset.mem_union_left _ haD)) hM' hx (hsafe.tr (Or.inr ⟨_, mv⟩))⟩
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
        have mv : (sys M sem E).move (D', σ, q) acc _ := EMove.mk hFσ hmE hmvσ ⟨z₃, hF₃⟩ (by
          rw [e₁]
          exact hd.mono_right (Finset.union_subset_union_left hD))
        refine ⟨1, acc, _, mv, id, FSRun.stopped ?_
          (Finset.mem_union_left _ (Finset.mem_union_left _ haD)) hM' hx (hsafe.tr (Or.inr ⟨_, mv⟩))⟩
        rw [e₁]
        exact names_step_sub hD
    | @done u w h1 h2 =>
      obtain ⟨b', w', hw', hb, hR'⟩ := (fewer_sim (M := M) (sem := sem) (E := E)).move u w acc u'
        ⟨h1, h2⟩ hmove
      exact ⟨0, b', w', hw', hb, FSRun.done hR'.1 hR'.2⟩
  bot n u w hR hb := by
    cases hR with
    | @run D D' σ τ q a pp pp' pq ps x hD haD hM hx hsafe =>
      obtain ⟨s, p₁, hs⟩ := hb
      by_cases hsa : s = a
      · rw [hsa] at hs
        exact (Tree.bot_ne_node _ _
          (Prod.mk.inj (Option.some.inj (hM.thr_a.symm.trans hs))).1.symm).elim
      · exact ⟨_, Relation.ReflTransGen.refl, hM.bot_down (fun v e => Tree.bot_ne_node _ _ e.symm) hs hsa⟩
    | @stopped D D' σ τ q a pp pp' pq ps x hD haD hM hx hsafe =>
      obtain ⟨s, p₁, hs⟩ := hb
      have hsa : s ≠ a := by
        rintro rfl
        rw [show (τ.stopThr s Q pq).pool.val s = none from FMap.val_erase_self _ _] at hs
        cases hs
      exact ⟨_, Relation.ReflTransGen.refl,
        hM.bot_down (fun v e => Tree.bot_ne_node _ _ e.symm)
          ((FMap.val_erase_of_ne _ hsa).symm.trans hs) hsa⟩
    | @done u w h1 h2 =>
      refine ⟨w, Relation.ReflTransGen.refl, ?_⟩
      show w.2.1.AtBot
      rw [h2]
      exact hb

theorem FSRun.same {n : ℕ} {u w : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}
    (h : FSRun M sem E t Q κs r n u w) :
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

theorem FSRun.dead [MulAction (FinPerm 𝔸) E.Q] (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {n : ℕ} {u w : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}
    (h : FSRun M sem E t Q κs r n u w) (hG : Sound M sem E u)
    (hK' : Known E w.1 w.2.1 w.2.2) (hne : u.2.1.pool.dom ≠ ∅) (hd : (sys M sem E).Dead u) :
    ∃ w', (sys M sem E).SReach w w' ∧ w'.2.1.pool.dom ≠ ∅ ∧ (sys M sem E).Dead w' := by
  cases h with
  | @run D D' σ τ q a pp pp' pq ps x hD haD hM hx hsafe =>
    obtain ⟨z, -, hw⟩ := waits_of_dead_sound hG hd hM.thr_a
    rcases hw.kind with e | e | ⟨k, e⟩ <;> cases e
  | @stopped D D' σ τ q a pp pp' pq ps x hD haD hM hx hsafe =>
    have ht : (τ.stopThr a Q pq).pool.val t = some (x.bind fun v => joinN a (r v), pp') :=
      (FMap.val_erase_of_ne _ hM.ne.symm).trans hM.thr_t
    obtain ⟨z, hF, hwt⟩ := waits_of_dead_sound hG hd ht
    obtain ⟨z₁, z', hFσ, e₁, hFτ, e', r'⟩ := hM.fits_stopped hF
    have hth : (τ.stopThr a Q pq).th.val a = some (Q, .stopped pq) :=
      FMap.val_insert_self _ _ _
    rcases Tree.cases x with rfl | ⟨v, rfl⟩ | ⟨α, κ, rfl⟩
    · rw [Tree.bot_bind] at hwt
      obtain ⟨α, κ, e⟩ := hwt.node
      exact (Tree.bot_ne_node _ _ e).elim
    · rw [Tree.ret_bind] at hwt
      cases hwt with
      | act hc _ _ => cases Tree.node_act_inj hc
      | join hc hrun =>
        cases Tree.node_act_inj hc
        cases (Prod.mk.inj (Option.some.inj (hrun.symm.trans hth))).2
      | acquire hc _ => cases Tree.node_act_inj hc
    · rw [Tree.bind_node] at hwt
      have hts : σ.pool.val t = some (Tree.node α fun b => (κ b).bind r, ps) := by
        rw [hM.thr_s, Tree.bind_node]
      have hthc : ∀ b Q₁ pq₁, σ.th.val b = some (Q₁, .stopped pq₁) →
          ∀ Q', (τ.stopThr a Q pq).th.val b ≠ some (Q', .running) := by
        intro b Q₁ pq₁ e Q' e'
        by_cases hb : b = a
        · rw [hb, hth] at e'
          cases (Prod.mk.inj (Option.some.inj e')).2
        · have e2 : (τ.stopThr a Q pq).th.val b = τ.th.val b := by
            show (τ.th.insert a _).val b = _
            rw [FMap.val_insert_of_ne _ hb]
          rw [e2, hM.fj.th_of_ne hb, e] at e'
          cases (Prod.mk.inj (Option.some.inj e')).2
      have hlkc : ∀ ℓ R, (τ.stopThr a Q pq).lk.val ℓ = some (R, .held) →
          σ.lk.val ℓ = some (R, .held) := fun ℓ R e => by
        rw [← hM.fj.lk_eq]
        exact e
      have hdead : (sys M sem E).Dead (D, σ, q) := by
        refine ⟨?_, ?_⟩
        · rintro ⟨s, p₁, hs⟩
          by_cases hst : s = t
          · rw [hst] at hs
            exact Tree.bot_ne_node _ _ (Prod.mk.inj (Option.some.inj (hs.symm.trans hts))).1
          · have hsa : s ≠ a := fun e => by
              rw [e, hM.fj.no_a] at hs
              cases hs
            exact hd.1 ⟨s, p₁,
              (FMap.val_erase_of_ne _ hsa).trans ((hM.fj.thr s hst hsa).trans hs)⟩
        · rintro u' (hs | ⟨acc, hm⟩)
          · cases hs with
            | @mk _ _ σ₁ _ s B N z₀ hF₀ hs hdis =>
              obtain rfl : z₁ = z₀ := hFσ.prod.func hF₀.prod
              have hdB : Disjoint B D := hdis.mono_right Finset.subset_union_left
              by_cases hst : s = t
              · rw [hst] at hs
                exact Step.not_of_waits hwt hFσ e₁ hthc hlkc hts hs hdB
              · have hsa : s ≠ a := fun e =>
                  FMap.not_mem_dom_iff.2 hM.fj.no_a (e ▸ hs.mem_pool)
                obtain ⟨⟨cs', ps'⟩, hcs⟩ :=
                  Option.ne_none_iff_exists'.1 ((σ.pool.hdom s).1 hs.mem_pool)
                have hρs : (τ.stopThr a Q pq).pool.val s = some (cs', ps') :=
                  (FMap.val_erase_of_ne _ hsa).trans ((hM.fj.thr s hst hsa).trans hcs)
                obtain ⟨z'', hF'', hws⟩ := waits_of_dead_sound hG hd hρs
                obtain rfl : z = z'' := hF.prod.func hF''.prod
                obtain ⟨α', κ', rfl⟩ := hws.node
                exact Step.not_of_waits hws hFσ e₁ hthc hlkc hcs hs hdB
          · cases hm with
            | @mk _ _ σ₁ _ q' B N l z₀ hF₀ hmE hmv hfit' hdis =>
              obtain rfl : z₁ = z₀ := hFσ.prod.func hF₀.prod
              have haB : a ∉ B := fun h' =>
                Finset.disjoint_left.1 hdis h' (Finset.mem_union_left _ haD)
              have hmade : a ∉ l.made := fun h' => haB (hK'.env.fresh _ _ _ _ _ _ hmE h')
              obtain ⟨τ₁, hmvτ, hM'⟩ := hM.move_up hFτ hmv hmade
              obtain ⟨x₁, hx₁⟩ := hF.join_env (join_comm (join_emp (E.part q))) ht
              have hg : (E.part q).2.1.val a = none := no_hdl_of_join (join_comm hx₁) hM.hd
              have htok : ∃ y, Join (runTok W a Q) (E.part q) y := by
                have h1 := bigJoin_join
                  (Cfg.tok_mem_slots.2 (FMap.mem_dom_of_eq_some hM.fj.tok_a))
                  Cfg.env_mem_slots (by simp) hFτ.prod
                rw [Cfg.part_tok_of hM.fj.tok_a] at h1
                exact h1
              obtain ⟨ρ₁, hmvρ, hU₁⟩ := hmvτ.restop hM.unst hg htok
              obtain ⟨z₂, hF₂⟩ := hfit'
              obtain ⟨z₃, hFσ₃, -, -, haz⟩ := hM.fits_down hFτ
              obtain ⟨z₂', hF₂', -⟩ := hM'.fits_up hF₂ (hmv.no_run hFσ₃ hF₂.prod haz hmade)
              have hpq : pq ∈ sem Q := hF.good.stopped a Q pq hth
              have hstop := Step.stop (M := M) (sem := sem) (g := E.part q') hM'.thr_a
                hM'.fj.tok_a hM'.fj.th_a hpq
              have hfitρ : Fits sem (τ₁.stopThr a Q pq) (E.part q') := hstop.fits ⟨z₂', hF₂'⟩
              obtain rfl : ρ₁ = τ₁.stopThr a Q pq := hU₁.1
              exact hd.2 _ (Or.inr ⟨acc, EMove.mk hF hmE hmvρ hfitρ (by
                rw [← e₁]
                exact hdis)⟩)
      exact ⟨_, Relation.ReflTransGen.refl,
        fun e => absurd (FMap.mem_dom_of_eq_some hM.thr_s) (by rw [e]; simp),
        dead_names hW hE hsem hK' hdead⟩
  | done h1 h2 =>
    obtain ⟨D, σ, q⟩ := u
    obtain ⟨D', σ', q'⟩ := w
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (show (σ', q') = (σ, q) from h2)
    exact ⟨_, Relation.ReflTransGen.refl, hne, dead_names hW hE hsem hK' hd⟩

end SSA.Pool
