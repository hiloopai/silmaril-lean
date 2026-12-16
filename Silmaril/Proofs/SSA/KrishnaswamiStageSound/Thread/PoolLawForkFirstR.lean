module

public import Silmaril.SSA.KrishnaswamiStageSound.Thread.PoolLawForkFirst.Thms
public import Silmaril.SSA.KrishnaswamiStageOps.Thread.PoolLawForkJoinR.Thms
public import Silmaril.SSA.KrishnaswamiStageSound.Thread.PoolStLe.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLawForkFirstR.lean
   Revision e1f18b62aefa62af75276aac76d6e8d9d032bd37. See docs/ssa/ssa-v2/krishnaswami-stage-sound.md. -/

public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {X : Type u} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {E : Env 𝔸 W Fml X}

variable [MulAction (FinPerm 𝔸) E.Q] {t : 𝔸} {P Q : Fml}
  {κs : (thrSigF 𝔸 Fml S).R ⟨.inr .stop, PUnit.unit⟩ → Tree (thrSigF 𝔸 Fml S).R X}
  {Zc Zd : Type u} {c : Tree (thrSigF 𝔸 Fml S).R Zc} {d : Tree (thrSigF 𝔸 Fml S).R Zd}
  {r : Zd → Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}

theorem FSRel.proof_dead (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {n : ℕ} {u w : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}
    (h : FSRel M sem E t Q κs r n u w) (hG : Sound M sem E u)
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

theorem BFRel.proof_dead (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {n : ℕ} {u w : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}
    (h : BFRel M sem E t Q κs r n u w) (hG : Sound M sem E u)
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

theorem proof_fork_first_stuck [Nominal 𝔸 Zc] (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hI : M.NoInvent) (hP : ∀ a, M.PersAct a)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hnb : ∀ (a : S.Act) (w : W), M.step a w ≠ some ∅)
    {D₀ G : Finset 𝔸} (hd : Tree.ChildStops d) (hloc : Machine.Acts (M.LocalNode Fml) c)
    (htot : ∀ pc pp : Part 𝔸 W Fml, pc ∈ sem P → Join pc pp p →
      ∃ (lvl : Fml → ℕ) (Qc : PostT 𝔸 W Fml Zc) (Sc : PostP 𝔸 W Fml) (m : WithTop ℕ)
        (O : Finset ℕ), M.SafeDTotRev True sem lvl Qc Sc D₀ c pc m O)
    (hs' : M.SafeDRev sem (fun _ => Set.univ) (fun _ => ∅) D₀
      (Tree.bind c fun _ => Tree.bind d r) p)
    {D D' : Finset 𝔸} {T : Tbl 𝔸 W Fml} {tk : FMap 𝔸 Fml}
    {out : FMap 𝔸 (X × Part 𝔸 W Fml)} {rest : Part 𝔸 W Fml} {q : E.Q}
    {u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} (hD : D' ⊆ D) (hD₀ : D₀ ⊆ D') (hGD : G ⊆ D)
    (hK : Known E D (⟨T, FMap.single t (Tree.node ⟨.inr .fork, (P, Q)⟩ (ffK κs c d r), p), tk,
      out, rest⟩ : Cfg 𝔸 S W Fml X) q)
    (hG : Sound M sem E
      (D, ⟨T, FMap.single t (Tree.node ⟨.inr .fork, (P, Q)⟩ (ffK κs c d r), p), tk, out, rest⟩,
        q))
    (hstep : (sys M sem E).step
      (D, ⟨T, FMap.single t (Tree.node ⟨.inr .fork, (P, Q)⟩ (ffK κs c d r), p), tk, out, rest⟩,
        q) u')
    (hKR : Known E D' (⟨T, FMap.single t (Tree.bind c fun _ => Tree.bind d r, p), tk, out,
      rest⟩ : Cfg 𝔸 S W Fml X) q)
    (hSR : Sound M sem E
      (D', ⟨T, FMap.single t (Tree.bind c fun _ => Tree.bind d r, p), tk, out, rest⟩, q)) :
    StLe M sem E G u'
      (D', ⟨T, FMap.single t (Tree.bind c fun _ => Tree.bind d r, p), tk, out, rest⟩, q) := by
  have hKu := Known.step hW (s := (D, _, q)) hK hstep
  have hSu := hG.step hstep
  obtain ⟨b, D₂, τ, rfl, hDD, hRF, hcont⟩ :=
    fork_first_runs hW hE hI hP hsem hd hloc htot hs' hD hD₀ hK hG hstep
  refine StLe.of_runsFirst hW hE hsem hnb hRF hKu hSu (hGD.trans hDD) fun D₁ y p' hrun => ?_
  obtain ⟨D₁', σ₁, hD₁, hreach, hFS⟩ := hcont D₁ y p' hrun
  have hKσ := Known.reach hW hreach hKR
  have hKl := Known.reach hW hrun.srun.reach hKu
  exact StLe.of_reach hreach (StLe.fewer hW hE hsem (StLe.of_stuck
    (stuck_of_isim hW (fs_isim hK.env.fresh) (fun _ _ _ h => h.same.1)
      (fun _ _ _ h hGu _ _ hKv hne hd => h.proof_dead hW hE hsem hGu hKv hne hd) hFS hKl
      (hKσ.mono hD₁) (hSu.reach hrun.srun.reach) ((hSR.reach hreach).mono hD₁))) hD₁ hKσ)

omit [MulAction (FinPerm 𝔸) E.Q] in
theorem LeR.proof_fork_first [Nominal 𝔸 Zc] (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hI : M.NoInvent) (hP : ∀ a, M.PersAct a)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hnb : ∀ (a : S.Act) (w : W), M.step a w ≠ some ∅)
    {D : Finset 𝔸} (hd : Tree.ChildStops d) (hloc : Machine.Acts (M.LocalNode Fml) c)
    (htot : ∀ pc pp : Part 𝔸 W Fml, pc ∈ sem P → Join pc pp p →
      ∃ (lvl : Fml → ℕ) (Qc : PostT 𝔸 W Fml Zc) (Sc : PostP 𝔸 W Fml) (m : WithTop ℕ)
        (O : Finset ℕ), M.SafeDTotRev True sem lvl Qc Sc D c pc m O)
    (hs : M.SafeDRev sem (fun _ => Set.univ) (fun _ => ∅) D
      (Tree.node ⟨.inr .fork, (P, Q)⟩ (ffK κs c d r)) p)
    (hs' : M.SafeDRev sem (fun _ => Set.univ) (fun _ => ∅) D
      (Tree.bind c fun _ => Tree.bind d r) p) :
    LeR M sem (fun _ => ∅) D (Tree.node ⟨.inr .fork, (P, Q)⟩ (ffK κs c d r))
      (Tree.bind c fun _ => Tree.bind d r) p :=
  LeR.of_leS_pools hW (fun _ _ _ => subset_rfl)
    (LeSRev.fork_first hW hE hI hP hsem hd hloc htot hs hs')
    fun E _ D₁ q t T o hD _ _ hK hK' hG hG' =>
      StLe.stuck hW hE hsem (StLe.of_lead
        (oneLd_lead_sound (D₀ := D₁)
          (Sw := fun u' v => Known E v.1 v.2.1 v.2.2 → Sound M sem E v → StLe M sem E D₁ u' v)
          fun hD' hD₀ hK₁ hG₁ hstep hKv hSv =>
            proof_fork_first_stuck hW hE hI hP hsem hnb hd hloc htot hs' hD' (hD.trans hD₀)
              (hD₀.trans hD') hK₁ hG₁ hstep hKv hSv)
        (fun x v' hR _ _ hdx => by
          cases hR with
          | mk _ _ _ hS =>
            obtain ⟨z, -, hw⟩ := waits_of_dead_sound hS hdx (FMap.val_single_self _ _)
            rcases hw.kind with e | e | ⟨k, e⟩ <;> cases e)
        (fun u₁ v₁ hsw _ hv₁ => hsw (Known.reach hW hv₁ hK') (hG'.reach hv₁))
        (OneLdSound.mk (Finset.Subset.refl D₁) (Finset.Subset.refl D₁) hK hG)) hK'

omit [MulAction (FinPerm 𝔸) E.Q] in
theorem LeR.proof_first_fork [Nominal 𝔸 Zc] (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hI : M.NoInvent) (hP : ∀ a, M.PersAct a)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hnb : ∀ (a : S.Act) (w : W), M.step a w ≠ some ∅)
    {D : Finset 𝔸} (hd : Tree.ChildStops d) (hloc : Machine.Acts (M.LocalNode Fml) c)
    (htot : ∀ pc pp : Part 𝔸 W Fml, pc ∈ sem P → Join pc pp p →
      ∃ (lvl : Fml → ℕ) (Qc : PostT 𝔸 W Fml Zc) (Sc : PostP 𝔸 W Fml) (m : WithTop ℕ)
        (O : Finset ℕ), M.SafeDTotRev True sem lvl Qc Sc D c pc m O)
    (hs : M.SafeDRev sem (fun _ => Set.univ) (fun _ => ∅) D
      (Tree.node ⟨.inr .fork, (P, Q)⟩ (ffK κs c d r)) p)
    (hs' : M.SafeDRev sem (fun _ => Set.univ) (fun _ => ∅) D
      (Tree.bind c fun _ => Tree.bind d r) p) :
    LeR M sem (fun _ => ∅) D (Tree.bind c fun _ => Tree.bind d r)
      (Tree.node ⟨.inr .fork, (P, Q)⟩ (ffK κs c d r)) p :=
  LeR.of_leS_pools hW (fun _ _ _ => subset_rfl)
    (LeSRev.first_fork_noAct hW hE hI hP hsem hd hloc htot hs hs')
    fun E _ D₁ q t T o hD _ hF hK hK' hG hG' => by
      obtain ⟨hRF, hcont⟩ := first_fork_runs hW hE hI hP hsem hd hloc htot hs hD hK' hK hG
        ((fits_one_iff (c' := Tree.node ⟨.inr .fork, (P, Q)⟩ (ffK κs c d r))).1 hF)
      refine StLe.stuck hW hE hsem (StLe.of_runsFirst hW hE hsem hnb hRF hK hG
        (Finset.Subset.refl D₁) fun D₂ y p' hrun => ?_) hK'
      obtain ⟨Dτ₁, τ₁, h3, hreach', hBF⟩ := hcont D₂ y p' hrun
      have hK₂ := Known.reach hW hrun.srun.reach hK
      have hS₂ := hG.reach hrun.srun.reach
      have hKτ := Known.reach hW hreach' hK'
      exact StLe.of_reach hreach' ((StLe.more hW hE hsem hK₂ hrun.names h3).trans
        (StLe.of_stuck (stuck_of_isim hW (bf_isim hW) (fun _ _ _ h => h.same.1)
          (fun _ _ _ h hGu _ _ hKv hne hd => h.proof_dead hW hE hsem hGu hKv hne hd) hBF
          (hK₂.mono h3) hKτ (hS₂.mono h3) (hG'.reach hreach'))))

end Pool

end SSA
