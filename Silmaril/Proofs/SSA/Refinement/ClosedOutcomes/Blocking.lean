module

public import Silmaril.SSA.Refinement.ClosedOutcomes.Defs
public import Silmaril.SSA.Refinement.ClosedOutcomes.Runs

/-!
**Neel Krishnaswami**, *ssa-v2*, `notes/concurrent/refinement.md` §§4.6, 4.12
at `865fa836e3bbe72b85a7368a80407a1c2f2f4c3c`. See `NOTICES/KrishnaswamiSSA`.
Silmaril adapts his SC `Thread/PoolClosed3–6` simulation to validity on runs.
-/

public section

namespace SSA.Refinement.ClosedOutcomes

open Nom SepAlg Pool
open scoped Pointwise ProdAlg

universe u

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u} [∀ k, Nominal 𝔸 (S.Arg k)]
  [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]

variable {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)} {t₀ : 𝔸} {g : Part 𝔸 W Fml}
  {Post : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
  {D D' : Finset 𝔸} {σs σs' : St 𝔸 S X} {w w' : W} {σ σ' : Cfg 𝔸 S W Fml X}

open DeadlockOutcomes

namespace Proofs

variable {B : Finset 𝔸}

omit [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [Nominal 𝔸 X]
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] in
private theorem lock_map {ℓ : 𝔸} :
    (σ.lk.val ℓ).map (fun e => e.2.st) = some LockSt.held ↔
      ∃ R, σ.lk.val ℓ = some (R, .held) := by
  cases h : σ.lk.val ℓ with
  | none => simp
  | some e => obtain ⟨R, state⟩ := e; cases state <;> simp [LockE.st]

omit [Nominal 𝔸 Fml] [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
private theorem waiting {c : Tree (thrSigF 𝔸 Fml S).R X} (h : Waiting σ (Tree.forget c)) :
    LocalOutcomes.Waits M σ w c := by
  rcases h with ⟨ℓ, κ, he, hl⟩ | ⟨a, κ, Q, he, hq⟩
  · obtain ⟨v, κ', rfl, hv, _⟩ := Tree.forget_eq_node he
    obtain rfl : v = ℓ := hv
    exact ⟨_, _, rfl, lock_map.mp hl⟩
  · obtain ⟨v, κ', rfl, hv, _⟩ := Tree.forget_eq_node he
    obtain rfl : v = a := hv
    exact ⟨_, _, rfl, Q, hq⟩

omit [Nominal 𝔸 Fml] [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
private theorem waiting_or_empty {t : 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}
    (ht : σ.pool.val t = some (c, p)) (h : LocalOutcomes.Waits M σ w c) :
    Waiting σ (Tree.forget c) ∨ EmptyAction M σ w := by
  obtain ⟨⟨k, v⟩, κ, rfl, hw⟩ := h
  cases k with
  | inl k => exact .inr ⟨t, _, _, k, v, _, ht, Tree.forget_node .., hw⟩
  | inr k =>
    cases k with
    | acquire => exact .inl (.inl ⟨v, _, Tree.forget_node .., lock_map.mpr hw⟩)
    | join =>
      obtain ⟨Q, hq⟩ := hw
      exact .inl (.inr ⟨v, _, Q, Tree.forget_node .., hq⟩)
    | fork | stop | detach | newlock | release | destroy => exact hw.elim

omit [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
theorem blockedAt_iff (fit : Fits sem σ g)
    (nf : ∀ {B K τ}, RunG M sem g D σ B K τ → ¬ LFault M sem K τ) :
    BlockedAt M sem (Pool.Env.still X g) D σ .unit .unit ↔
      StuckAt M sem (Pool.Env.still X g) D σ .unit .unit ∨ ReachesEmpty M sem g D σ := by
  have no K τ (hr : (sys M sem (Pool.Env.still X g)).Reach (D, σ, .unit) (K, τ, .unit)) :=
    nf (reach_still_iff.mp hr).choose_spec
  rw [LocalOutcomes.stuckAt_iff (E := Pool.Env.still X g) fit no]
  constructor
  · rintro ⟨K, τ, z, hr, hf, hw | he⟩
    · refine .inl ⟨K, τ, z, hr, Finset.nonempty_iff_ne_empty.mp hw.1, hf,
        fun t c p ht => waiting (hw.2 t c p ht), ?_⟩
      intro b v h
      cases h with | mk _ hm _ _ _ => exact hm
    · exact .inr ⟨_, K, τ, z, (reach_still_iff.mp hr).choose_spec, hf, he⟩
  · rintro (⟨K, τ, z, hr, live, hf, hw, _⟩ | ⟨B, K, τ, z, hr, hf, he⟩)
    · refine ⟨K, τ, z, hr, hf, ?_⟩
      by_cases he : EmptyAction M τ z.1
      · exact .inr he
      · exact .inl ⟨Finset.nonempty_iff_ne_empty.mpr live, fun t c p ht =>
          (waiting_or_empty ht (hw t c p ht)).resolve_right he⟩
    · exact ⟨K, τ, z, reach_still_iff.mpr ⟨B, hr⟩, hf, .inr he⟩

/-- The root cannot disappear without a result. A fork cannot reuse its id. -/
private def Root (t₀ : 𝔸) (σ : Cfg 𝔸 S W Fml X) : Prop :=
  t₀ ∉ σ.tok.dom ∧ (t₀ ∈ σ.pool.dom ∨ t₀ ∈ σ.out.dom)

omit [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
private theorem root_run (hr : RunG M sem g D σ B D' σ') (h : Root t₀ σ) : Root t₀ σ' := by
  induction hr with
  | refl => exact h
  | step hs _ ih =>
    apply ih
    cases hs with
    | mk _ hs _ =>
      cases hs <;>
        simp only [Root, Cfg.setThr, Cfg.setTok, Cfg.withTbl, Cfg.setRest, Cfg.dropThr,
          Cfg.dropTok, Cfg.putOut, FMap.dom_insert, FMap.dom_erase, Finset.mem_insert,
          Finset.mem_erase] at h ⊢
      all_goals grind only [FMap.mem_dom_of_eq_some]

private theorem retire {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml X} (hR : Related M sem Post t₀ g D σs w σ) :
    ∃ B D' σ', RunG M sem g D σ B D' σ' ∧ Related M sem Post t₀ g D' σs w σ' ∧
      ∀ t c p, σ'.pool.val t = some (c, p) → ¬ Ended (Tree.forget c) := by
  by_cases hh : ∃ t c p, σ.pool.val t = some (c, p) ∧ Ended (Tree.forget c)
  · obtain ⟨t, c, p, hp, he⟩ := hh
    obtain ⟨D₁, σ₁, hs, hr, hdel⟩ := hR.leave hp he
    have hlt : σ₁.pool.dom.card < σ.pool.dom.card := by
      rw [hdel, FMap.dom_erase]
      exact Finset.card_erase_lt_of_mem (FMap.mem_dom_of_eq_some hp)
    obtain ⟨_, _, _, htail, hlast, hn⟩ := retire hr
    exact ⟨_, _, _, .step hs htail, hlast, hn⟩
  · exact ⟨∅, _, _, .refl _ _, hR, fun t c p hp he => hh ⟨t, c, p, hp, he⟩⟩
termination_by σ.pool.dom.card

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
private theorem waiting_of_disabled (hc : Corr t₀ D σs σ) {tr : Tree (thrSig 𝔸 S).R X}
    (hn : ¬ Ended tr) (hd : ¬ σs.EnabledT tr) : Waiting σ tr := by
  by_contra hw
  apply hd
  refine ⟨hn, ?_, ?_⟩
  · intro ℓ κ he hl
    exact hw (.inl ⟨ℓ, κ, he, (hc.lk ℓ).symm.trans hl⟩)
  · intro a κ he hj
    obtain ⟨hm, t, ht, hne⟩ := St.joinWait_iff.mp hj
    obtain ⟨c, p, hp, _⟩ := hc.of_tree ht hne
    obtain ⟨⟨Q, e⟩, hq⟩ := FMap.mem_dom_iff.mp ((hc.th a).mp hm)
    have er := (hc.run a Q e hq).mpr (FMap.mem_dom_of_eq_some hp)
    exact hw (.inr ⟨a, κ, Q, he, er ▸ hq⟩)

omit [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [Nominal 𝔸 X]
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] in
private theorem waiting_live {tr : Tree (thrSig 𝔸 S).R X} (hw : Waiting σ tr) : ¬ Ended tr := by
  rcases hw with ⟨ℓ, κ, rfl, _⟩ | ⟨a, κ, _, rfl, _⟩
  · exact not_ended_acquire ℓ κ
  · exact not_ended_join a κ

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
private theorem disabled_of_waiting (hc : Corr t₀ D σs σ) (hw : AllWaiting σ) :
    (¬ ∃ x, σs.Done x) ∧ ∀ i, ¬ σs.Enabled i := by
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨t, ht⟩ := hw.1
    obtain ⟨⟨c, p⟩, hp⟩ := FMap.mem_dom_iff.mp ht
    obtain ⟨i, _, _, hi⟩ := hc.of_pool hp
    exact waiting_live (hw.2 t c p hp) ((St.done_iff.mp hx).2 i _ hi)
  · rintro i ⟨tr, ht, hn, hl, hj⟩
    obtain ⟨c, p, hp, rfl⟩ := hc.of_tree ht hn
    rcases hw.2 _ c p hp with ⟨ℓ, κ, he, hm⟩ | ⟨a, κ, Q, he, hq⟩
    · exact hl ℓ κ he ((hc.lk ℓ).trans hm)
    · apply hj a κ he
      have ha := (hc.run a Q _ hq).mp rfl
      obtain ⟨⟨c', p'⟩, hp'⟩ := FMap.mem_dom_iff.mp ha
      obtain ⟨j, _, ej, ht'⟩ := hc.of_pool hp'
      have hj' : j = Sum.inl a := by
        cases j with
        | inl b => exact congrArg Sum.inl ej
        | inr _ =>
          change t₀ = a at ej
          rw [← ej, hc.main_not_th] at hq
          cases hq
      exact St.joinWait_iff.mpr ⟨(hc.th a).mpr (FMap.mem_dom_of_eq_some hq), _,
        hj' ▸ ht', waiting_live (hw.2 a c' p' hp')⟩

theorem blocking (hE : M.Equivariant) {c : Tree (thrSigF 𝔸 Fml S).R X} {k : Part 𝔸 W Fml}
    (hinit : Related M sem Post t₀ g D (St.init (Tree.forget c)) w (Cfg.closed t₀ c k)) :
    M.withSched.Blocked (run (St.init (Tree.forget c))) w ↔
      BlockedAt M sem (Pool.Env.still X g) D (Cfg.closed t₀ c k) .unit .unit := by
  rw [Machine.blocked_run_iff hE]
  constructor
  · rintro ⟨s, v, hr, hb⟩
    obtain ⟨π, _, _, _, hg, hR⟩ := Related.reach_forward hE hr 1 (by rwa [one_smul, one_smul])
    have hb' := (Machine.body_blocked_iff.mpr hb).smul (Machine.withSched_equivariant hE) π
    rw [smul_body] at hb'
    obtain ⟨_, D', σ', tail, hR', live⟩ := retire hR
    have path := hg.trans tail
    obtain ⟨τ', fit⟩ := hR'.whole
    refine ⟨D', σ', _, reach_still_iff.mpr ⟨_, path⟩, fit, ?_⟩
    rcases Machine.body_blocked_iff.mp hb' with ⟨nd, ne⟩ | ⟨i, a, b, κ, hi, he⟩
    · left
      refine ⟨?_, fun t c' p hp => ?_⟩
      · by_contra nh
        have hz := Finset.not_nonempty_iff_eq_empty.mp nh
        have hroot : Root t₀ (Cfg.closed t₀ c k) := by
          simp [Root, Cfg.closed]
        rcases (root_run path hroot).2 with hp | ho
        · simp [hz] at hp
        · obtain ⟨⟨x, p⟩, hx⟩ := FMap.mem_dom_iff.mp ho
          exact nd ⟨x, hR'.corr.done_of_out hz hx⟩
      · obtain ⟨i, _, _, hi⟩ := hR'.corr.of_pool hp
        exact waiting_of_disabled hR'.corr (live _ _ _ hp) (fun he => ne i ⟨_, hi, he⟩)
    · obtain ⟨c', p, hp, eq⟩ := hR'.corr.of_tree hi (not_ended_base a b κ)
      exact .inr ⟨_, c', p, a, b, κ, hp, eq.symm, he⟩
  · rintro ⟨D', σ', z, hr, fit, hb⟩
    obtain ⟨_, path⟩ := reach_still_iff.mp hr
    obtain ⟨s, v, hR, hr, _⟩ := Related.run_back path _ _ hinit
    obtain ⟨_, rfl⟩ := hR.whole_eq fit
    refine ⟨s, v, hr, ?_⟩
    rcases hb with hw | ⟨t, c', p, a, b, κ, hp, eq, he⟩
    · exact .inl (disabled_of_waiting hR.corr hw)
    · obtain ⟨i, _, _, hi⟩ := hR.corr.of_pool hp
      exact .inr ⟨i, a, b, κ, eq ▸ hi, he⟩

end Proofs
end SSA.Refinement.ClosedOutcomes
