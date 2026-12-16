module

public import Silmaril.SSA.Refinement.Reorder.Thms
public import Silmaril.SSA.KrishnaswamiB387.Thread.PoolLawForkPast.Thms
public import Silmaril.Proofs.SSA.Refinement.Reorder.Ready
import Silmaril.Proofs.SSA.Refinement.Reorder.Body
import Silmaril.Proofs.SSA.Refinement.Reorder.Swap

/-! Adapted from Neel Krishnaswami, *ssa-v2*, `lean/SSA/SC/Thread/PoolLawForkFirst.lean`.
See `NOTICES/KrishnaswamiSSA`. The run invariant uses local fault freedom. -/

public section

namespace SSA.Refinement.Reorder.Proofs

universe u

open Nom SepAlg Pool NoFault
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {M : Machine 𝔸 S W}

variable {E : Pool.Env 𝔸 W Fml X}

inductive Forward (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : Pool.Env 𝔸 W Fml X) [MulAction (FinPerm 𝔸) E.Q] (t : 𝔸)
    (Q : Fml) (κs : (thrSigF 𝔸 Fml S).R ⟨.inr .stop, PUnit.unit⟩ → Tree (thrSigF 𝔸 Fml S).R X)
    {Zd : Type u} (r : Zd → Tree (thrSigF 𝔸 Fml S).R X) :
    ℕ → Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q → Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q → Prop
  /-- the child is at `stop` -/
  | run {D D' : Finset 𝔸} {σ τ : Cfg 𝔸 S W Fml X} {q : E.Q} {a : 𝔸}
      {pp pp' pq ps : Part 𝔸 W Fml} {x : Tree (thrSigF 𝔸 Fml S).R Zd} : D' ⊆ D → a ∈ D →
      FJThr a t Q (x.bind r) (x.bind fun v => joinN a (r v)) (stopN κs) pp pp' pq ps σ τ →
      Tree.ChildStops x →
      Ready M sem E t (D', σ, q) →
      Forward M sem E t Q κs r 2 (D, τ, q) (D', σ, q)
  /-- the child has stopped -/
  | stopped {D D' : Finset 𝔸} {σ τ : Cfg 𝔸 S W Fml X} {q : E.Q} {a : 𝔸}
      {pp pp' pq ps : Part 𝔸 W Fml} {x : Tree (thrSigF 𝔸 Fml S).R Zd} : D' ⊆ D → a ∈ D →
      FJThr a t Q (x.bind r) (x.bind fun v => joinN a (r v)) (stopN κs) pp pp' pq ps σ τ →
      Tree.ChildStops x →
      Ready M sem E t (D', σ, q) →
      Forward M sem E t Q κs r 1 (D, τ.stopThr a Q pq, q) (D', σ, q)
  /-- the parent has joined the child -/
  | done {u w : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} : w.1 ⊆ u.1 → w.2 = u.2 →
      Forward M sem E t Q κs r 0 u w

inductive Backward (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : Pool.Env 𝔸 W Fml X)
    [MulAction (FinPerm 𝔸) E.Q] (t : 𝔸) (Q : Fml)
    (κs : (thrSigF 𝔸 Fml S).R ⟨.inr .stop, PUnit.unit⟩ → Tree (thrSigF 𝔸 Fml S).R X)
    {Zd : Type u} (r : Zd → Tree (thrSigF 𝔸 Fml S).R X) :
    ℕ → Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q → Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q → Prop
  /-- the child is at `stop` -/
  | run {D D' : Finset 𝔸} {σ τ : Cfg 𝔸 S W Fml X} {q : E.Q} {a : 𝔸}
      {pp pp' pq ps : Part 𝔸 W Fml} {x : Tree (thrSigF 𝔸 Fml S).R Zd} : D' ⊆ D → a ∈ D →
      FJThr a t Q (x.bind r) (x.bind fun v => joinN a (r v)) (stopN κs) pp pp' pq ps σ τ →
      Tree.ChildStops x →
      Ready M sem E t (D', τ, q) →
      pq ∈ sem Q → Known E D σ q → Fits sem τ (E.part q) →
      Backward M sem E t Q κs r 0 (D, σ, q) (D', τ, q)
  /-- the parent has joined the child -/
  | done {u w : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} : w.1 ⊆ u.1 → w.2 = u.2 →
      Backward M sem E t Q κs r 0 u w

section Sim

variable [MulAction (FinPerm 𝔸) E.Q] {t : 𝔸} {Q : Fml}
  {κs : (thrSigF 𝔸 Fml S).R ⟨.inr .stop, PUnit.unit⟩ → Tree (thrSigF 𝔸 Fml S).R X}
  {Zd : Type u} {r : Zd → Tree (thrSigF 𝔸 Fml S).R X}

theorem forward_sim (hW : NomSepAlg.W1 𝔸 W) (hfr : ∀ q B N l acc q', E.move q B N l acc q' → l.made ⊆ B) :
    (sys M sem E).ISim (sys M sem E) (Forward M sem E t Q κs r) where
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
        obtain ⟨_, hserial, _⟩ := hM.fits_down hF
        have root := hsafe.head hserial hM.thr_s
        by_cases hsa : s = a
        · rw [hsa] at hs
          obtain ⟨rfl, rfl, -, rfl⟩ := hs.stop_inv hM.thr_a hM.fj.th_a hM.fj.tok_a
          exact Or.inr ⟨1, by decide, Forward.stopped
            (hD.trans (Finset.subset_union_left.trans Finset.subset_union_left)) haD' hM hx
            hsafe⟩
        · obtain ⟨σ', z, x', pp₁, pp₁', ps₁, hFσ, ez, hstepσ, hM', hx'⟩ :=
            step_down_body hM hx root hF hs hsa haB hdB (fun v hv hst => by
              rw [hst] at hs
              have ht : τ.pool.val t = some (joinN a (r v), pp') := by
                rw [hM.thr_t, hv, Tree.ret_bind]
              obtain ⟨pq₁, p', T', -, -, hact, -⟩ := hs.join_inv ht
              obtain ⟨Q', p₀, -, ha₁, -, -⟩ := hact.join_inv
              rw [hM.fj.th_a] at ha₁
              cases (Prod.mk.inj (Option.some.inj ha₁)).2)
          have step := EStep.mk (D := D') hFσ hstepσ (by
            rw [ez]
            exact hd.mono_right (Finset.union_subset_union_left hD))
          refine Or.inl ⟨2, _, _, step, Relation.ReflTransGen.refl,
            Forward.run ?_ haD' hM' hx' (hsafe.reach hW (Sys.Reach.step step))⟩
          rw [ez]
          exact names_step_sub hD
    | @stopped D D' σ τ q a pp pp' pq ps x hD haD hM hx hsafe =>
      cases hstep with
      | @mk _ _ ρ₁ _ s B N z hF hs hd =>
        obtain ⟨z₁, z', hserial, -, hFτ, e', r'⟩ := hM.fits_stopped hF
        have root := hsafe.head hserial hM.thr_s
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
          refine Or.inr ⟨0, by decide, Forward.done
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
              exact not_join hM hFτ root e₁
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
              exact not_detach hM hFτ root e₁
            · rintro rfl
              have h1 : p.2.1.val b = some ⟨Q'⟩ := hdl_sub ⟨p₀, hjn⟩
              rw [hM.no_hdl hFτ hp' hst] at h1
              cases h1
          obtain ⟨τ', hsτ, hU'⟩ := hs.unstop hM.unst haB hF hFτ e' r' hnj hnd
          obtain ⟨σ', z₂, x', pp₁, pp₁', ps₁, hFσ, ez, hstepσ, hM', hx'⟩ :=
            step_down_body hM hx root hFτ hsτ hsa haB hdB hret
          obtain rfl : ρ₁ = τ'.stopThr a Q pq := hU'.1
          have ez' : z₂.1 = z.1 := ez.trans e'
          have step := EStep.mk (D := D') hFσ hstepσ (by
            rw [ez']
            exact hd.mono_right (Finset.union_subset_union_left hD))
          refine Or.inl ⟨1, _, _, step, Relation.ReflTransGen.refl,
            Forward.stopped ?_ haD' hM' hx' (hsafe.reach hW (Sys.Reach.step step))⟩
          rw [ez']
          exact names_step_sub hD
    | @done u w h1 h2 =>
      obtain ⟨w', hw', hR'⟩ := (fewer_sim (M := M) (sem := sem) (E := E)).step u w u' ⟨h1, h2⟩
        hstep
      exact Or.inl ⟨0, w', w', hw', Relation.ReflTransGen.refl, Forward.done hR'.1 hR'.2⟩
  move n u w acc u' hR hmove := by
    cases hR with
    | @run D D' σ τ q a pp pp' pq ps x hD haD hM hx hsafe =>
      cases hmove with
      | @mk _ _ τ₁ _ q' B N l z' hF hmE hmv hfit' hd =>
        obtain ⟨z, hFσ, ez, -, -⟩ := hM.fits_down hF
        obtain ⟨σ₁, hmvσ, hM'⟩ := hM.move_down hF hmv
        obtain ⟨z₂', hF₂'⟩ := hfit'
        obtain ⟨z₂, hF₂, -⟩ := hM'.fits_down hF₂'
        have move := EMove.mk (D := D') (mv := fun x B N l x' => E.move x B N l acc x') hFσ hmE hmvσ ⟨z₂, hF₂⟩ (by
          rw [ez]
          exact hd.mono_right (Finset.union_subset_union_left hD))
        refine ⟨2, acc, _, move, id, Forward.run ?_
          (Finset.mem_union_left _ (Finset.mem_union_left _ haD)) hM' hx (hsafe.reach hW (Sys.Reach.move move))⟩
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
        have move := EMove.mk (D := D') (mv := fun x B N l x' => E.move x B N l acc x') hFσ hmE hmvσ ⟨z₃, hF₃⟩ (by
          rw [e₁]
          exact hd.mono_right (Finset.union_subset_union_left hD))
        refine ⟨1, acc, _, move, id, Forward.stopped ?_
          (Finset.mem_union_left _ (Finset.mem_union_left _ haD)) hM' hx (hsafe.reach hW (Sys.Reach.move move))⟩
        rw [e₁]
        exact names_step_sub hD
    | @done u w h1 h2 =>
      obtain ⟨b', w', hw', hb, hR'⟩ := (fewer_sim (M := M) (sem := sem) (E := E)).move u w acc u'
        ⟨h1, h2⟩ hmove
      exact ⟨0, b', w', hw', hb, Forward.done hR'.1 hR'.2⟩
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

theorem Forward.same {n : ℕ} {u w : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}
    (h : Forward M sem E t Q κs r n u w) :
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

theorem backward_sim (hW : NomSepAlg.W1 𝔸 W) :
    (sys M sem E).ISim (sys M sem E) (Backward M sem E t Q κs r) where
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
        have root := (hsafe.more hD).head hFτ hM.thr_t
        by_cases hst : s = t
        · rw [hst] at hs
          have step : ∀ (hnr : ∀ v, x ≠ Tree.ret v)
              (hns : ∀ κ, x ≠ Tree.node ⟨.inr .stop, PUnit.unit⟩ κ),
              (∃ m w₁ w', (sys M sem E).step (D', τ, q) w₁ ∧ (sys M sem E).SReach w₁ w' ∧
                Backward M sem E t Q κs r m (D ∪ N ∪ supp z.1, σ₁, q) w') ∨
              ∃ m, m < 0 ∧ Backward M sem E t Q κs r m (D ∪ N ∪ supp z.1, σ₁, q) (D', τ, q) := by
            intro hnr hns
            obtain ⟨τ', α, κ, b, pp₁, pp₁', ps₁, hxe, hstepτ, hM'⟩ :=
              step_par_up hM hx hnr hns hFτ hs haB root hdB
            exact Or.inl ⟨0, _, _, EStep.mk hFτ hstepτ hdis, Relation.ReflTransGen.refl,
              Backward.run hsub haD' hM' ((hxe ▸ hx).sub b)
                (hsafe.reach hW (Sys.Reach.step (EStep.mk hFτ hstepτ hdis)))
                hpq hK' (hstepτ.fits ⟨z', hFτ⟩)⟩
          rcases Tree.cases x with rfl | ⟨v, rfl⟩ | ⟨α, κ, rfl⟩
          · exact step (fun v => Tree.bot_ne_ret v) (fun κ => Tree.bot_ne_node _ κ)
          · have hM₀ := hM.mid_ret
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
              Backward.done ?_ rfl⟩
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
              have h1 := root.stop _ (by rw [e, Tree.bind_node])
              exact absurd h1 (Set.notMem_empty _)
        · obtain ⟨τ', hstepτ, hM'⟩ := hM.step_other_up hFτ hs hst haB
          exact Or.inl ⟨0, _, _, EStep.mk hFτ hstepτ hdis, Relation.ReflTransGen.refl,
            Backward.run hsub haD' hM' hx
              (hsafe.reach hW (Sys.Reach.step (EStep.mk hFτ hstepτ hdis)))
              hpq hK' (hstepτ.fits ⟨z', hFτ⟩)⟩
    | @done u w h1 h2 =>
      obtain ⟨w', hw', hR'⟩ := (fewer_sim (M := M) (sem := sem) (E := E)).step u w u' ⟨h1, h2⟩
        hstep
      exact Or.inl ⟨0, w', w', hw', Relation.ReflTransGen.refl, Backward.done hR'.1 hR'.2⟩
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
        have move := EMove.mk (D := D') (mv := fun x B N l x' => E.move x B N l acc x') hFτ hmE hmvτ ⟨z₂', hF₂'⟩ (by
          rw [← ez]
          exact hd.mono_right (Finset.union_subset_union_left hD))
        refine ⟨0, acc, _, move, id, Backward.run ?_
          (Finset.mem_union_left _ (Finset.mem_union_left _ haD)) hM' hx
          (hsafe.reach hW (Sys.Reach.move move))
          hpq hK' ⟨z₂', hF₂'⟩⟩
        rw [← ez]
        exact names_step_sub hD
    | @done u w h1 h2 =>
      obtain ⟨b', w', hw', hb, hR'⟩ := (fewer_sim (M := M) (sem := sem) (E := E)).move u w acc u'
        ⟨h1, h2⟩ hmove
      exact ⟨0, b', w', hw', hb, Backward.done hR'.1 hR'.2⟩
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
            hM.mid_ret.finish (M := M) (E := E) (q := q) hFτ hpq D'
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

theorem Backward.same {n : ℕ}
    {u w : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} (h : Backward M sem E t Q κs r n u w) :
    w.2.2 = u.2.2 ∧ (u.2.1.pool.dom = ∅ → w.2.1 = u.2.1) := by
  cases h with
  | run hD haD hM hx hsafe hpq hK hfit =>
    exact ⟨rfl, fun he => (Finset.notMem_empty t
      (Eq.mp (congrArg (t ∈ ·) he) (FMap.mem_dom_of_eq_some hM.thr_s))).elim⟩
  | done h1 h2 => exact ⟨by rw [h2], fun _ => by rw [h2]⟩

end Sim

end SSA.Refinement.Reorder.Proofs
