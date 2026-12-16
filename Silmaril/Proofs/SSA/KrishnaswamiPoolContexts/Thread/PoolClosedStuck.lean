module

public import Silmaril.SSA.KrishnaswamiPoolContexts.Thread.PoolClosedStuck.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolClosedStuck.lean
   Revision 9daa368d952fdf2143a269b7e345d5d424755cbb. See docs/ssa/ssa-v2/krishnaswami-pool-contexts.md. -/

public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Machine

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  {M : Machine 𝔸 S W} {X : Type u} [Nominal 𝔸 X] {σ σ' : St 𝔸 S X} {w w' : W}

theorem PoolDeadlocks.proof_deadN (h : PoolDeadlocks M σ w) : ∃ n, PoolDeadN M n σ w := by
  obtain ⟨σ', w', hr, hs⟩ := h
  induction hr with
  | refl σ w => exact ⟨0, .here hs⟩
  | step hst _ ih =>
    obtain ⟨n, hn⟩ := ih hs
    exact ⟨n + 1, .step hst hn⟩

theorem PoolDeadN.proof_smul (hE : M.Equivariant) {n : ℕ} (h : PoolDeadN M n σ w) (π : FinPerm 𝔸) :
    PoolDeadN M n (π • σ) (π • w) := by
  induction h with
  | here hs => exact .here (hs.smul hE π)
  | step hs _ ih => exact .step (hs.smul hE π) ih

theorem PoolDeadlocks.proof_chain (hE : M.Equivariant) {α : Type*} (R : St 𝔸 S X → W → α → Prop)
    (F : α → Finset 𝔸) (T : α → Finset 𝔸 → α → Prop)
    (hstep : ∀ (σ : St 𝔸 S X) (w : W) (a : α) (B : Finset 𝔸) (σ' : St 𝔸 S X) (w' : W),
      R σ w a → PoolStep M σ w B σ' w' → Disjoint B (F a) → ∃ a', T a B a' ∧ R σ' w' a')
    {a : α} (h : PoolDeadlocks M σ w) (hR : R σ w a) :
    ∃ (B₁ : Finset 𝔸) (σ₁ : St 𝔸 S X) (w₁ : W) (a₁ : α),
      Chain T a B₁ a₁ ∧ R σ₁ w₁ a₁ ∧ PoolStuck M σ₁ w₁ := by
  obtain ⟨n, hn⟩ := h.proof_deadN
  clear h
  induction n generalizing σ w a with
  | zero =>
    cases hn with
    | here hs => exact ⟨∅, σ, w, a, Chain.refl a, hR, hs⟩
  | succ n ih =>
    cases hn with
    | @step _ _ σ' _ w₀ B hs htl =>
      obtain ⟨ρ, hρfix, hρD⟩ := exists_fresh_swap B (F a ∪ supp σ ∪ supp w)
      have hfix' : ∀ b, b ∉ B → b ∈ F a ∪ supp σ ∪ supp w → ρ b = b :=
        fun b h1 h2 => hρfix b h1 fun h3 => Finset.disjoint_left.1 hρD h3 h2
      have hρσ : ρ • σ = σ := smul_eq_of_fixes_supp fun b hb =>
        hfix' b (fun hB => Finset.disjoint_left.1 hs.disjoint_st hB hb) (by simp [hb])
      have hρw : ρ • w = w := smul_eq_of_fixes_supp fun b hb =>
        hfix' b (fun hB => Finset.disjoint_left.1 hs.disjoint_w hB hb) (by simp [hb])
      have hs' := hs.smul hE ρ
      rw [hρσ, hρw] at hs'
      obtain ⟨a', hT, hR'⟩ := hstep σ w a _ _ _ hR hs' (hρD.mono_right fun b hb => by
        simp only [Finset.mem_union]; exact Or.inl (Or.inl hb))
      obtain ⟨B₂, σ₂, w₂, a₂, hch, hR₂, hst⟩ := ih hR' (htl.proof_smul hE ρ)
      exact ⟨_, σ₂, w₂, a₂, Chain.step hT hch, hR₂, hst⟩

end Machine

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]

variable {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)} {t₀ : 𝔸} {g : Part 𝔸 W Fml}
  {D D' : Finset 𝔸} {σs σs' : St 𝔸 S X} {w w' : W} {σ σ' : Cfg 𝔸 S W Fml X}

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
theorem proof_mainOk_closed (c : Tree (thrSigF 𝔸 Fml S).R X) (k : Part 𝔸 W Fml) :
    MainOk t₀ (Cfg.closed t₀ c k : Cfg 𝔸 S W Fml X) :=
  ⟨fun h => (by
      obtain ⟨b, hb⟩ := FMap.mem_dom_iff.1 h
      cases hb),
    Or.inl (FMap.mem_dom_of_eq_some (FMap.val_single_self _ _))⟩

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
theorem Step.proof_mainOk {s : 𝔸} {B N : Finset 𝔸} (h : Step M sem σ g s B N σ') (ht : t₀ ∉ B)
    (hm : MainOk t₀ σ) : MainOk t₀ σ' := by
  unfold MainOk at hm ⊢
  cases h with
  | stop _ htok _ _ =>
    have hne : t₀ ≠ s := fun e => hm.1 (e ▸ FMap.mem_dom_of_eq_some htok)
    simp only [Cfg.withTbl, Cfg.dropThr, Cfg.dropTok, FMap.dom_erase, Finset.mem_erase] at hm ⊢
    tauto
  | stopRest _ htok _ _ _ =>
    have hne : t₀ ≠ s := fun e => hm.1 (e ▸ FMap.mem_dom_of_eq_some htok)
    simp only [Cfg.dropThr, Cfg.setRest, Cfg.dropTok, FMap.dom_erase, Finset.mem_erase] at hm ⊢
    tauto
  | _ =>
    simp only [Cfg.setThr, Cfg.withTbl, Cfg.dropThr, Cfg.putOut, Cfg.setTok, FMap.dom_insert,
      FMap.dom_erase, Finset.mem_insert, Finset.mem_erase, Finset.mem_singleton] at hm ht ⊢
    tauto

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
theorem GStep.proof_mainOk {B : Finset 𝔸} (h : GStep M sem g D σ B D' σ') (ht : t₀ ∈ D)
    (hm : MainOk t₀ σ) : MainOk t₀ σ' := by
  cases h with
  | mk _ hst hd =>
    exact hst.proof_mainOk (fun hb => Finset.disjoint_left.1 hd hb (Finset.mem_union_left _ ht)) hm

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
theorem RunG.proof_mainOk {B : Finset 𝔸} (h : RunG M sem g D σ B D' σ') (ht : t₀ ∈ D)
    (hm : MainOk t₀ σ) : MainOk t₀ σ' := by
  induction h with
  | refl D σ => exact hm
  | step hs _ ih => exact ih ((RunG.single hs).subset ht) (hs.proof_mainOk ht hm)

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
theorem RunG.proof_first {B : Finset 𝔸} (h : RunG M sem g D σ B D' σ') :
    (D' = D ∧ σ' = σ) ∨ ∃ B₁ D₁ σ₁, GStep M sem g D σ B₁ D₁ σ₁ := by
  cases h with
  | refl => exact Or.inl ⟨rfl, rfl⟩
  | step hs _ => exact Or.inr ⟨_, _, _, hs⟩

namespace RelRev

theorem proof_settle (hR : RelRev M sem t₀ g D σs w σ) (hno : ∀ i, ¬ σs.Enabled i) :
    ∃ D' σ', RunG M sem g D σ ∅ D' σ' ∧ RelRev M sem t₀ g D' σs w σ' ∧
      ∀ B D'' σ'', ¬ GStep M sem g D' σ' B D'' σ'' := by
  generalize hn : σ.pool.dom.card = n
  induction n using Nat.strong_induction_on generalizing D σ with
  | _ n ih =>
    by_cases hg : ∃ B D'' σ'', GStep M sem g D σ B D'' σ''
    · obtain ⟨B, D₁, σ₁, hgs⟩ := hg
      rcases hR.backward hgs with ⟨rfl, hR', hlt⟩ | ⟨σs', w', hps, -⟩
      · obtain ⟨D', σ', hrun, hR'', hdead⟩ := ih _ (by rw [← hn]; exact hlt) hR' rfl
        have hrun' := RunG.step hgs hrun
        rw [Finset.union_empty] at hrun'
        exact ⟨D', σ', hrun', hR'', hdead⟩
      · obtain ⟨i, hi⟩ := hps.enabled
        exact (hno i hi).elim
    · exact ⟨D, σ, RunG.refl D σ, hR, fun B D'' σ'' h => hg ⟨B, D'', σ'', h⟩⟩

theorem proof_run_reaches {B : Finset 𝔸} (hrun : RunG M sem g D σ B D' σ') :
    ∀ (σs : St 𝔸 S X) (w : W), RelRev M sem t₀ g D σs w σ →
      ∃ σs' w', RelRev M sem t₀ g D' σs' w' σ' ∧ M.PoolReaches σs w σs' w' := by
  induction hrun with
  | refl D σ => exact fun σs w hR => ⟨σs, w, hR, .refl _ _⟩
  | step hs _ ih =>
    intro σs w hR
    rcases hR.backward hs with ⟨-, hR', -⟩ | ⟨σs₁, w₁, hps, hR'⟩
    · exact ih σs w hR'
    · obtain ⟨σs', w', hR'', hre⟩ := ih σs₁ w₁ hR'
      exact ⟨σs', w', hR'', .step hps hre⟩

theorem proof_not_enabled (hnb : ∀ a w, M.step a w ≠ some ∅) (hR : RelRev M sem t₀ g D σs w σ)
    (hnf : ¬ M.PoolFault σs w) (hbot : ¬ σ.AtBot)
    (hno : ∀ B D' σ', ¬ GStep M sem g D σ B D' σ') (i : Thr 𝔸) : ¬ σs.Enabled i := by
  rintro ⟨tr, htr, hen⟩
  have hfw : ∀ (B : Finset 𝔸) (σs' : St 𝔸 S X) (w' : W), M.PoolStep σs w B σs' w' →
      Disjoint B D → False := by
    intro B σs' w' hps hd
    obtain ⟨D₁, σ₁, D', σ', hrun, hgs, -⟩ := hR.forward hps hd
    rcases hrun.proof_first with ⟨rfl, rfl⟩ | ⟨B₁, D₂, σ₂, h⟩
    · exact hno _ _ _ hgs
    · exact hno _ _ _ h
  rcases Machine.turn_cases M w htr hen with ⟨rfl, -⟩ | ⟨k, v, κ, rfl, -⟩ | ⟨f, -, hf⟩ |
    ⟨σ₁, -, hs⟩ | ⟨-, hflt⟩
  · obtain ⟨c, p, hp, hc⟩ := hR.corr.of_tree htr not_ended_bot
    have hb : c = ⊥ := by
      have h := hc.symm
      unfold Tree.forget at h
      exact Tree.mapSig_eq_bot_iff.1 h
    exact hbot ⟨_, p, hb ▸ hp⟩
  · cases e : M.step ⟨k, v⟩ w with
    | none => exact hnf (.base htr e)
    | some O =>
      rcases Set.eq_empty_or_nonempty O with rfl | ⟨o, ho⟩
      · exact hnb _ _ e
      · obtain ⟨B, ⟨b, w'⟩, rfl, hB⟩ := Res.exists_rep_disjoint o (D ∪ supp σs ∪ supp w)
        have hB' : Disjoint (B ∩ supp (b, w')) (D ∪ supp σs ∪ supp w) :=
          hB.mono_left Finset.inter_subset_left
        refine hfw (B ∩ supp (b, w')) _ w' (.base htr ⟨O, e, ?_, Finset.inter_subset_right,
          hB'.mono_right Finset.subset_union_right⟩
          (hB'.mono_right (Finset.subset_union_right.trans Finset.subset_union_left)))
          (hB'.mono_right (Finset.subset_union_left.trans Finset.subset_union_left))
        rw [Res.mk_inter_supp]
        exact ho
  · obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset (D ∪ supp σs ∪ supp w)
    simp only [Finset.mem_union, not_or] at ha
    exact hfw {a} _ _ (hf a ha.1.2 ha.2) (Finset.disjoint_singleton_left.2 ha.1.1)
  · exact hfw ∅ _ _ hs (Finset.disjoint_empty_left _)
  · exact hnf hflt

end RelRev

section Closed

variable {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {c : Tree (thrSigF 𝔸 Fml S).R X}
  {k : Part 𝔸 W Fml} {τ : Tok 𝔸 Fml}

theorem proof_stuckAt_of_blocked_closed (hE : M.Equivariant) (hnb : ∀ a w, M.step a w ≠ some ∅)
    (hs : M.SafeDRev sem Q (fun _ => ∅) D c k)
    (hF : FitsAt sem (Cfg.one ⟨FMap.empty, FMap.empty⟩ t₀ c k none) g (w, τ))
    (hτ : τ.2.2.dom ⊆ D) (ht₀ : t₀ ∈ D)
    (hb : M.withSched.Blocked (run (St.init (Tree.forget c))) w) :
    StuckAt M sem (Env.still X g) D (Cfg.one ⟨FMap.empty, FMap.empty⟩ t₀ c k none) PUnit.unit
      PUnit.unit := by
  have hR := RelRev.init (M := M) hs hF hτ ht₀
  obtain ⟨B₂, σs₂, w₂, ⟨D₂, σ₂⟩, hch, hR₂, hst⟩ :=
    Machine.PoolDeadlocks.proof_chain hE
      (fun σs w (a : Finset 𝔸 × Cfg 𝔸 S W Fml X) => RelRev M sem t₀ g a.1 σs w a.2)
      (fun a => a.1) (fun a B a' => RunG M sem g a.1 a.2 B a'.1 a'.2)
      (fun σs w a B σs' w' hR hps hd => by
        obtain ⟨D₁, σ₁, D', σ', hrun, hgs, hR'⟩ := hR.forward hps hd
        exact ⟨(D', σ'), hrun.snoc hgs, hR'⟩)
      (Machine.poolDeadlocks_of_blocked hE hb) (a := (D, Cfg.closed t₀ c k)) hR
  have hrun := RunG.of_chain hch
  have hR₂' : RelRev M sem t₀ g D₂ σs₂ w₂ σ₂ := hR₂
  -- with (I0), the scheduler is not done and no thread is enabled
  obtain ⟨hnd, hno⟩ : (¬ ∃ x, σs₂.Done x) ∧ ∀ i, ¬ σs₂.Enabled i := by
    rcases hst with h | ⟨i, k₁, v, κ, -, he⟩
    · exact h
    · exact (hnb _ _ he).elim
  obtain ⟨D₃, σ₃, hfl, hR₃, hdead⟩ := hR₂'.proof_settle hno
  have hall := hrun.trans hfl
  have hm : MainOk t₀ σ₃ := hall.proof_mainOk ht₀ (proof_mainOk_closed c k)
  refine ⟨D₃, σ₃, reach_still_iff.2 ⟨_, hall⟩, fun h0 => ?_, fun hbot => ?_, fun s' htr => ?_⟩
  · -- the pool has a thread: if not, the main thread has returned and the scheduler is done
    rcases hm.2 with h | h
    · rw [h0] at h
      exact Finset.notMem_empty _ h
    · obtain ⟨⟨x, p⟩, hout⟩ := FMap.mem_dom_iff.1 h
      exact hnd ⟨x, hR₃.corr.done_of_out h0 hout⟩
  · -- no thread is at `⊥`: it would be enabled
    obtain ⟨t, p, hp⟩ := hbot
    obtain ⟨i, -, -, htr⟩ := hR₃.corr.of_pool hp
    exact hno i ⟨_, htr, by rw [Tree.forget_bot]; exact St.enabledT_bot _⟩
  · -- no step, and the environment has no move
    rcases htr with hs' | ⟨acc, hmv⟩
    · obtain ⟨B, hg⟩ := estep_still_iff.1 hs'
      exact hdead _ _ _ hg
    · cases hmv with
      | mk _ hmv _ _ _ => exact hmv.elim

theorem proof_blocked_of_stuckAt_closed (hE : M.Equivariant) (hnb : ∀ a w, M.step a w ≠ some ∅)
    (hs : M.SafeDRev sem Q (fun _ => ∅) D c k)
    (hF : FitsAt sem (Cfg.one ⟨FMap.empty, FMap.empty⟩ t₀ c k none) g (w, τ))
    (hτ : τ.2.2.dom ⊆ D) (ht₀ : t₀ ∈ D)
    (hnf : ¬ M.withSched.Faults (run (St.init (Tree.forget c))) w)
    (hst : StuckAt M sem (Env.still X g) D (Cfg.one ⟨FMap.empty, FMap.empty⟩ t₀ c k none)
      PUnit.unit PUnit.unit) :
    M.withSched.Blocked (run (St.init (Tree.forget c))) w := by
  have hR := RelRev.init (M := M) hs hF hτ ht₀
  obtain ⟨D', σ', hr, hne, hbot, hdead⟩ := hst
  obtain ⟨B, hrun⟩ := reach_still_iff.1 hr
  obtain ⟨σs', w', hR', hre⟩ := RelRev.proof_run_reaches hrun _ _ hR
  have hno : ∀ B D'' σ'', ¬ GStep M sem g D' σ' B D'' σ'' := fun B D'' σ'' h =>
    hdead (D'', σ'', PUnit.unit) (Or.inl (estep_still_iff.2 ⟨B, h⟩))
  have hnf' : ¬ M.PoolFault σs' w' := fun h =>
    hnf (Machine.faults_of_poolFaults hE ⟨σs', w', hre, h⟩)
  refine Machine.blocked_of_poolDeadlocks hE ⟨σs', w', hre, Or.inl ⟨?_, ?_⟩⟩
  · -- not done: a thread of the pool that has ended would leave it
    rintro ⟨x, hx⟩
    obtain ⟨t, ht⟩ := Finset.nonempty_iff_ne_empty.2 hne
    obtain ⟨⟨c₁, p⟩, hcp⟩ := FMap.mem_dom_iff.1 ht
    obtain ⟨i, -, -, htr⟩ := hR'.corr.of_pool hcp
    obtain ⟨D₁, σ₁, hgs, -, -⟩ := hR'.leave hcp ((St.done_iff.1 hx).2 i _ htr)
    exact hno _ _ _ hgs
  · exact hR'.proof_not_enabled hnb hnf' hbot hno

end Closed

end Pool

end SSA
