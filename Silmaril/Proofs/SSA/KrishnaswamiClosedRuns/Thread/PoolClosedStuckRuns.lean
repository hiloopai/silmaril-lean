module

public import Silmaril.SSA.KrishnaswamiClosedRuns.Thread.PoolClosed6.Thms
public import Silmaril.SSA.KrishnaswamiPoolContexts.Thread.PoolClosedStuck.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolClosedStuckRuns.lean
   Revision 990f4482dfe327f5a27021e26ae4f34469b577f9.
   See docs/ssa/ssa-v2/comparisons/krishnaswami-closed-runs.md. -/

public section

universe u

namespace SSA

open Nom SepAlg Pool
open scoped Pointwise ProdAlg

namespace SC.Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]

variable {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)} {t₀ : 𝔸} {g : Part 𝔸 W Fml}
  {D D' : Finset 𝔸} {σs σs' : St 𝔸 S X} {w w' : W} {σ σ' : Cfg 𝔸 S W Fml X}

theorem RelRuns.proof_settle (hR : RelRuns M sem t₀ g D σs w σ) (hno : ∀ i, ¬ σs.Enabled i) :
    ∃ D' σ', RunG M sem g D σ ∅ D' σ' ∧ RelRuns M sem t₀ g D' σs w σ' ∧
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

theorem RelRuns.proof_run_reaches {B : Finset 𝔸} (hrun : RunG M sem g D σ B D' σ') :
    ∀ (σs : St 𝔸 S X) (w : W), RelRuns M sem t₀ g D σs w σ →
      ∃ σs' w', RelRuns M sem t₀ g D' σs' w' σ' ∧ M.PoolReaches σs w σs' w' := by
  induction hrun with
  | refl D σ => exact fun σs w hR => ⟨σs, w, hR, .refl _ _⟩
  | step hs _ ih =>
    intro σs w hR
    rcases hR.backward hs with ⟨-, hR', -⟩ | ⟨σs₁, w₁, hps, hR'⟩
    · exact ih σs w hR'
    · obtain ⟨σs', w', hR'', hre⟩ := ih σs₁ w₁ hR'
      exact ⟨σs', w', hR'', .step hps hre⟩

theorem RelRuns.proof_not_enabled (hnb : ∀ a w, M.step a w ≠ some ∅)
    (hR : RelRuns M sem t₀ g D σs w σ)
    (hbot : ¬ σ.AtBot)
    (hno : ∀ B D' σ', ¬ GStep M sem g D σ B D' σ') (i : Thr 𝔸) : ¬ σs.Enabled i := by
  rintro ⟨tr, htr, hen⟩
  have hnf : ¬ M.PoolFault σs w := hR.not_poolFault
  have hfw : ∀ (B : Finset 𝔸) (σs' : St 𝔸 S X) (w' : W), M.PoolStep σs w B σs' w' →
      Disjoint B D → False := by
    intro B σs' w' hps hd
    obtain ⟨D₁, σ₁, D', σ', hrun, hgs, -⟩ := hR.forward hps hd
    rcases hrun.first with ⟨rfl, rfl⟩ | ⟨B₁, D₂, σ₂, h⟩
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

variable {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {c : Tree (thrSigF 𝔸 Fml S).R X}
  {k : Part 𝔸 W Fml} {τ : Tok 𝔸 Fml}

theorem proof_stuckAt_of_blocked_closed_of_rel (hE : M.Equivariant)
    (hnb : ∀ a w, M.step a w ≠ some ∅)
    (hR : RelRuns M sem t₀ g D (St.init (Tree.forget c)) w
      (Cfg.one ⟨FMap.empty, FMap.empty⟩ t₀ c k none))
    (ht₀ : t₀ ∈ D) (hb : M.withSched.Blocked (run (St.init (Tree.forget c))) w) :
    StuckAt M sem (SSA.Pool.Env.still X g) D (Cfg.one ⟨FMap.empty, FMap.empty⟩ t₀ c k none)
      PUnit.unit PUnit.unit := by
  obtain ⟨B₂, σs₂, w₂, ⟨D₂, σ₂⟩, hch, hR₂, hst⟩ :=
    Machine.PoolDeadlocks.chain hE
      (fun σs w (a : Finset 𝔸 × Cfg 𝔸 S W Fml X) => RelRuns M sem t₀ g a.1 σs w a.2)
      (fun a => a.1) (fun a B a' => RunG M sem g a.1 a.2 B a'.1 a'.2)
      (fun σs w a B σs' w' hR hps hd => by
        obtain ⟨D₁, σ₁, D', σ', hrun, hgs, hR'⟩ := hR.forward hps hd
        exact ⟨(D', σ'), hrun.snoc hgs, hR'⟩)
      (Machine.poolDeadlocks_of_blocked hE hb) (a := (D, Cfg.closed t₀ c k)) hR
  have hrun := RunG.of_chain hch
  have hR₂' : RelRuns M sem t₀ g D₂ σs₂ w₂ σ₂ := hR₂
  obtain ⟨hnd, hno⟩ : (¬ ∃ x, σs₂.Done x) ∧ ∀ i, ¬ σs₂.Enabled i := by
    rcases hst with h | ⟨i, k₁, v, κ, -, he⟩
    · exact h
    · exact (hnb _ _ he).elim
  obtain ⟨D₃, σ₃, hfl, hR₃, hdead⟩ := hR₂'.proof_settle hno
  have hall := hrun.trans hfl
  have hm : MainOk t₀ σ₃ := hall.mainOk ht₀ (mainOk_closed c k)
  refine ⟨D₃, σ₃, reach_still_iff.2 ⟨_, hall⟩, fun h0 => ?_, fun hbot => ?_, fun s' htr => ?_⟩
  ·
    rcases hm.2 with h | h
    · rw [h0] at h
      exact Finset.notMem_empty _ h
    · obtain ⟨⟨x, p⟩, hout⟩ := FMap.mem_dom_iff.1 h
      exact hnd ⟨x, hR₃.corr.done_of_out h0 hout⟩
  ·
    obtain ⟨t, p, hp⟩ := hbot
    obtain ⟨i, -, -, htr⟩ := hR₃.corr.of_pool hp
    exact hno i ⟨_, htr, by rw [Tree.forget_bot]; exact St.enabledT_bot _⟩
  ·
    rcases htr with hs' | ⟨acc, hmv⟩
    · obtain ⟨B, hg⟩ := estep_still_iff.1 hs'
      exact hdead _ _ _ hg
    · cases hmv with
      | mk _ hmv _ _ _ => exact hmv.elim

theorem proof_blocked_of_stuckAt_closed_of_rel (hE : M.Equivariant)
    (hnb : ∀ a w, M.step a w ≠ some ∅)
    (hR : RelRuns M sem t₀ g D (St.init (Tree.forget c)) w
      (Cfg.one ⟨FMap.empty, FMap.empty⟩ t₀ c k none))
    (hst : StuckAt M sem (SSA.Pool.Env.still X g) D (Cfg.one ⟨FMap.empty, FMap.empty⟩ t₀ c k none)
      PUnit.unit PUnit.unit) :
    M.withSched.Blocked (run (St.init (Tree.forget c))) w := by
  obtain ⟨D', σ', hr, hne, hbot, hdead⟩ := hst
  obtain ⟨B, hrun⟩ := reach_still_iff.1 hr
  obtain ⟨σs', w', hR', hre⟩ := RelRuns.proof_run_reaches hrun _ _ hR
  have hno : ∀ B D'' σ'', ¬ GStep M sem g D' σ' B D'' σ'' := fun B D'' σ'' h =>
    hdead (D'', σ'', PUnit.unit) (Or.inl (estep_still_iff.2 ⟨B, h⟩))
  refine Machine.blocked_of_poolDeadlocks hE ⟨σs', w', hre, Or.inl ⟨?_, ?_⟩⟩
  ·
    rintro ⟨x, hx⟩
    obtain ⟨t, ht⟩ := Finset.nonempty_iff_ne_empty.2 hne
    obtain ⟨⟨c₁, p⟩, hcp⟩ := FMap.mem_dom_iff.1 ht
    obtain ⟨i, -, -, htr⟩ := hR'.corr.of_pool hcp
    obtain ⟨D₁, σ₁, hgs, -, -⟩ := hR'.leave hcp ((St.done_iff.1 hx).2 i _ htr)
    exact hno _ _ _ hgs
  · exact hR'.proof_not_enabled hnb hbot hno

end SC.Pool

end SSA
