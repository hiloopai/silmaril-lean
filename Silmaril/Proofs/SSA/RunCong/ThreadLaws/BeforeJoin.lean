module

public import Silmaril.Proofs.SSA.RunCong.ThreadLaws.Swap
public import Silmaril.SSA.KrishnaswamiStageSound.Thread.PoolLawForkFirstR.Thms

/-!
Adaptations of Krishnaswami’s PoolLawForkFirst and PoolLawForkFirstR.
The parallel pool remains valid as the parent follows the sequential thread.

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

inductive BFRun (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : Env 𝔸 W Fml X)
    [MulAction (FinPerm 𝔸) E.Q] (t : 𝔸) (Q : Fml)
    (κs : (thrSigF 𝔸 Fml S).R ⟨.inr .stop, PUnit.unit⟩ → Tree (thrSigF 𝔸 Fml S).R X)
    {Zd : Type u} (r : Zd → Tree (thrSigF 𝔸 Fml S).R X) :
    ℕ → Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q → Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q → Prop
  /-- the child is at `stop` -/
  | run {D D' : Finset 𝔸} {σ τ : Cfg 𝔸 S W Fml X} {q : E.Q} {a : 𝔸}
      {pp pp' pq ps : Part 𝔸 W Fml} {x : Tree (thrSigF 𝔸 Fml S).R Zd} : D' ⊆ D → a ∈ D →
      FJThr a t Q (x.bind r) (x.bind fun v => joinN a (r v)) (stopN κs) pp pp' pq ps σ τ →
      Tree.ChildStops x →
      Valid M sem E (fun _ => Set.univ) (fun _ => ∅) t (D', τ, q) →
      pq ∈ sem Q → Known E D σ q → Fits sem τ (E.part q) →
      BFRun M sem E t Q κs r 0 (D, σ, q) (D', τ, q)
  /-- the parent has joined the child -/
  | done {u w : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} : w.1 ⊆ u.1 → w.2 = u.2 →
      BFRun M sem E t Q κs r 0 u w

variable {t : 𝔸} {P Q : Fml}
  {κs : (thrSigF 𝔸 Fml S).R ⟨.inr .stop, PUnit.unit⟩ → Tree (thrSigF 𝔸 Fml S).R X}
  {Zc Zd : Type u} {c : Tree (thrSigF 𝔸 Fml S).R Zc} {d : Tree (thrSigF 𝔸 Fml S).R Zd}
  {r : Zd → Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}

theorem bf_run_isim [MulAction (FinPerm 𝔸) E.Q] (hW : NomSepAlg.W1 𝔸 W) :
    (sys M sem E).ISim (sys M sem E) (BFRun M sem E t Q κs r) where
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
        by_cases hst : s = t
        · rw [hst] at hs
          have step : ∀ (hnr : ∀ v, x ≠ Tree.ret v)
              (hns : ∀ κ, x ≠ Tree.node ⟨.inr .stop, PUnit.unit⟩ κ),
              (∃ m w₁ w', (sys M sem E).step (D', τ, q) w₁ ∧ (sys M sem E).SReach w₁ w' ∧
                BFRun M sem E t Q κs r m (D ∪ N ∪ supp z.1, σ₁, q) w') ∨
              ∃ m, m < 0 ∧ BFRun M sem E t Q κs r m (D ∪ N ∪ supp z.1, σ₁, q) (D', τ, q) := by
            intro hnr hns
            obtain ⟨τ', α, κ, b, pp₁, pp₁', ps₁, hxe, hstepτ, hM'⟩ :=
              hM.step_par_up_head hx hnr hns hFτ hs haB (hsafe.sound.runHead hM.thr_t)
                (hdB.mono_right hD)
            exact Or.inl ⟨0, _, _, EStep.mk hFτ hstepτ hdis, Relation.ReflTransGen.refl,
              BFRun.run hsub haD' hM' ((hxe ▸ hx).sub b)
                (hsafe.tr (Or.inl (EStep.mk hFτ hstepτ hdis)))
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
              BFRun.done ?_ rfl⟩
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
              exact (hsafe.here.2.stop _ _ (by rw [hM.thr_t, e, Tree.bind_node])).elim
        · obtain ⟨τ', hstepτ, hM'⟩ := hM.step_other_up hFτ hs hst haB
          exact Or.inl ⟨0, _, _, EStep.mk hFτ hstepτ hdis, Relation.ReflTransGen.refl,
            BFRun.run hsub haD' hM' hx
              (hsafe.tr (Or.inl (EStep.mk hFτ hstepτ hdis)))
              hpq hK' (hstepτ.fits ⟨z', hFτ⟩)⟩
    | @done u w h1 h2 =>
      obtain ⟨w', hw', hR'⟩ := (fewer_sim (M := M) (sem := sem) (E := E)).step u w u' ⟨h1, h2⟩
        hstep
      exact Or.inl ⟨0, w', w', hw', Relation.ReflTransGen.refl, BFRun.done hR'.1 hR'.2⟩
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
        have mv : (sys M sem E).move (D', τ, q) acc _ := EMove.mk hFτ hmE hmvτ ⟨z₂', hF₂'⟩ (by
          rw [← ez]
          exact hd.mono_right (Finset.union_subset_union_left hD))
        refine ⟨0, acc, _, mv, id, BFRun.run ?_
          (Finset.mem_union_left _ (Finset.mem_union_left _ haD)) hM' hx
          (hsafe.tr (Or.inr ⟨_, mv⟩)) hpq hK' ⟨z₂', hF₂'⟩⟩
        rw [← ez]
        exact names_step_sub hD
    | @done u w h1 h2 =>
      obtain ⟨b', w', hw', hb, hR'⟩ := (fewer_sim (M := M) (sem := sem) (E := E)).move u w acc u'
        ⟨h1, h2⟩ hmove
      exact ⟨0, b', w', hw', hb, BFRun.done hR'.1 hR'.2⟩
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

theorem BFRun.same [MulAction (FinPerm 𝔸) E.Q] {n : ℕ}
    {u w : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} (h : BFRun M sem E t Q κs r n u w) :
    w.2.2 = u.2.2 ∧ (u.2.1.pool.dom = ∅ → w.2.1 = u.2.1) := by
  cases h with
  | run hD haD hM hx hsafe hpq hK hfit =>
    exact ⟨rfl, fun he => (Finset.notMem_empty t
      (Eq.mp (congrArg (t ∈ ·) he) (FMap.mem_dom_of_eq_some hM.thr_s))).elim⟩
  | done h1 h2 => exact ⟨by rw [h2], fun _ => by rw [h2]⟩

theorem BFRun.dead [MulAction (FinPerm 𝔸) E.Q] (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {n : ℕ} {u w : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}
    (h : BFRun M sem E t Q κs r n u w) (hG : Sound M sem E u)
    (hK' : Known E w.1 w.2.1 w.2.2) (hne : u.2.1.pool.dom ≠ ∅) (hd : (sys M sem E).Dead u) :
    ∃ w', (sys M sem E).SReach w w' ∧ w'.2.1.pool.dom ≠ ∅ ∧ (sys M sem E).Dead w' := by
  cases h with
  | @run D D' σ τ q a pp pp' pq ps x hD haD hM hx hsafe hpq hK hfit =>
    obtain ⟨z, hFσ, hwt⟩ := waits_of_dead_sound hG hd hM.thr_s
    obtain ⟨z', hF'⟩ := hfit
    rcases Tree.cases x with rfl | ⟨v, rfl⟩ | ⟨α, κ, rfl⟩
    · rw [Tree.bot_bind] at hwt
      obtain ⟨α, κ, e⟩ := hwt.node
      exact (Tree.bot_ne_node _ _ e).elim
    · -- `d` has returned: the child stops and the parent joins it
      obtain ⟨v₁, D'', h1, h2, -⟩ :=
        hM.mid_ret.finish (M := M) (E := E) (q := q) hF' hpq D'
      have hr : (sys M sem E).SReach (D', τ, q) (D'', σ, q) :=
        Relation.ReflTransGen.head h1 (Relation.ReflTransGen.single h2)
      exact ⟨_, hr, hne, dead_names hW hE hsem (Known.reach hW hr.reach hK') hd⟩
    · -- the thread waits in `d`: the child stops, and the pool is dead
      rw [Tree.bind_node] at hwt
      have hstop := Step.stop (M := M) (sem := sem) (g := E.part q) hM.thr_a hM.fj.tok_a
        hM.fj.th_a hpq
      have e1 := EStep.mk (D := D') hF' hstop (Finset.disjoint_empty_left _)
      obtain ⟨zρ, hFρ⟩ := hstop.fits ⟨z', hF'⟩
      obtain ⟨z₁, z'', hFσ₁, e₁, hFτ, -, -⟩ := hM.fits_stopped hFρ
      obtain rfl : z = z₁ := hFσ.prod.func hFσ₁.prod
      have ht : (τ.stopThr a Q pq).pool.val t =
          some (Tree.node α fun b => (κ b).bind fun v => joinN a (r v), pp') := by
        rw [← Tree.bind_node]
        exact (FMap.val_erase_of_ne _ hM.ne.symm).trans hM.thr_t
      have hna : (τ.stopThr a Q pq).pool.val a = none := FMap.val_erase_self _ _
      have hthc : ∀ b Q₁ pq₁, (τ.stopThr a Q pq).th.val b = some (Q₁, .stopped pq₁) →
          ∀ Q', σ.th.val b ≠ some (Q', .running) := by
        intro b Q₁ pq₁ e Q' e'
        by_cases hb : b = a
        · rw [hb, hM.fj.na] at e'
          cases e'
        · have e2 : (τ.stopThr a Q pq).th.val b = τ.th.val b := by
            show (τ.th.insert a _).val b = _
            rw [FMap.val_insert_of_ne _ hb]
          rw [e2, hM.fj.th_of_ne hb, e'] at e
          cases (Prod.mk.inj (Option.some.inj e)).2
      have hlkc : ∀ ℓ R, σ.lk.val ℓ = some (R, .held) →
          (τ.stopThr a Q pq).lk.val ℓ = some (R, .held) := fun ℓ R e => by
        show τ.lk.val ℓ = _
        rw [hM.fj.lk_eq]
        exact e
      have hdead : (sys M sem E).Dead (D, τ.stopThr a Q pq, q) := by
        refine ⟨?_, ?_⟩
        · rintro ⟨s, p₁, hs⟩
          by_cases hsa : s = a
          · rw [hsa, hna] at hs
            cases hs
          · by_cases hst : s = t
            · rw [hst] at hs
              exact Tree.bot_ne_node _ _ (Prod.mk.inj (Option.some.inj (hs.symm.trans ht))).1
            · exact hd.1 ⟨s, p₁, (hM.fj.thr s hst hsa).symm.trans
                ((FMap.val_erase_of_ne _ hsa).symm.trans hs)⟩
        · rintro u' (hs | ⟨acc, hm⟩)
          · cases hs with
            | @mk _ _ ρ₁ _ s B N z₀ hF₀ hs hdis =>
              obtain rfl : zρ = z₀ := hFρ.prod.func hF₀.prod
              have hdB : Disjoint B D := hdis.mono_right Finset.subset_union_left
              have hsa : s ≠ a := fun e => by
                have h1 := hs.mem_pool
                rw [e, FMap.mem_dom_iff, hna] at h1
                obtain ⟨_, h2⟩ := h1
                cases h2
              by_cases hst : s = t
              · rw [hst] at hs
                exact Step.not_of_waits hwt hFρ e₁.symm hthc hlkc ht hs hdB
              · obtain ⟨⟨cs', ps'⟩, hcs⟩ := Option.ne_none_iff_exists'.1
                  (((τ.stopThr a Q pq).pool.hdom s).1 hs.mem_pool)
                have hσs : σ.pool.val s = some (cs', ps') :=
                  (hM.fj.thr s hst hsa).symm.trans ((FMap.val_erase_of_ne _ hsa).symm.trans hcs)
                obtain ⟨z₃, hF₃, hws⟩ := waits_of_dead_sound hG hd hσs
                obtain rfl : z = z₃ := hFσ.prod.func hF₃.prod
                obtain ⟨α', κ', rfl⟩ := hws.node
                exact Step.not_of_waits hws hFρ e₁.symm hthc hlkc hcs hs hdB
          · cases hm with
            | @mk _ _ ρ₁ _ q' B N l z₀ hF₀ hmE hmv hfit'' hdis =>
              obtain rfl : zρ = z₀ := hFρ.prod.func hF₀.prod
              obtain ⟨x₁, hx₁⟩ := hFρ.join_env (join_comm (join_emp (E.part q))) ht
              have hg : (E.part q).2.1.val a = none := no_hdl_of_join (join_comm hx₁) hM.hd
              have hmade : a ∉ l.made := fun h' => Finset.disjoint_left.1 hdis
                (hK.env.fresh _ _ _ _ _ _ hmE h') (Finset.mem_union_left _ haD)
              obtain ⟨τ₁, hmvτ, hU'⟩ := hmv.unstop hM.unst hg hmade
              obtain ⟨σ₁, hmvσ, hM'⟩ := hM.move_down hFτ hmvτ
              obtain rfl : ρ₁ = τ₁.stopThr a Q pq := hU'.1
              obtain ⟨z₂, hF₂⟩ := hfit''
              obtain ⟨z₃, -, hF₃, -, -, -, -⟩ := hM'.fits_stopped hF₂
              exact hd.2 _ (Or.inr ⟨acc, EMove.mk hFσ hmE hmvσ ⟨z₃, hF₃⟩ (by
                rw [e₁]
                exact hdis)⟩)
      exact ⟨_, Relation.ReflTransGen.single e1,
        fun e => absurd (FMap.mem_dom_of_eq_some ht)
          (by rw [show (τ.stopThr a Q pq).pool.dom = ∅ from e]; simp),
        dead_names hW hE hsem (Known.step hW (s := (D', τ, q)) hK' e1) hdead⟩
  | done h1 h2 =>
    obtain ⟨D, σ, q⟩ := u
    obtain ⟨D', σ', q'⟩ := w
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (show (σ', q') = (σ, q) from h2)
    exact ⟨_, Relation.ReflTransGen.refl, hne, dead_names hW hE hsem hK' hd⟩

end SSA.Pool
