module

public import Silmaril.SSA.DeadlockOutcomes.Open.Defs

/-!
# Blocking beside a stationary environment

The freshening argument adapts Neel Krishnaswami's `Machine.PoolExits.chain`
and the permutation induction in `ClosedPoolSafety`. The retirement argument
generalizes Krishnaswami's `Pool.Rel.flush` to a mixture of ended and waiting threads.
-/

public section

universe u

namespace SSA.DeadlockOutcomes.Proofs

open Nom SepAlg Pool
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W Fml X : Type u}
  [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [Nominal 𝔸 X]
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)} {t₀ : 𝔸} {g : Part 𝔸 W Fml}
  {D D' B : Finset 𝔸} {σs σs' : St 𝔸 S X} {w w' : W} {σ σ' : Cfg 𝔸 S W Fml X}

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

/-- Reachability correspondence up to a permutation of private names. -/
private theorem forward (hE : M.Equivariant) (hr : M.PoolReaches σs w σs' w')
    (π : FinPerm 𝔸) (hR : Rel M sem t₀ g D (π • σs) (π • w) σ) :
    ∃ ρ : FinPerm 𝔸, ∃ B D' σ', RunG M sem g D σ B D' σ' ∧
      Rel M sem t₀ g D' (ρ • σs') (ρ • w') σ' := by
  induction hr generalizing π D σ with
  | refl => exact ⟨π, ∅, _, _, .refl _ _, hR⟩
  | @step s s₁ _ v v₁ _ B hs _ ih =>
    have hs₁ := hs.smul hE π
    obtain ⟨ρ, hfix, hd⟩ := exists_fresh_swap (B.map π.toEmbedding)
      (D ∪ supp (π • s) ∪ supp (π • v))
    have hsfix : ρ • π • s = π • s := smul_eq_of_fixes_supp fun b hb =>
      hfix b (fun h => Finset.disjoint_left.mp hs₁.disjoint_st h hb)
        (fun h => Finset.disjoint_left.mp hd h (by simp [hb]))
    have hvfix : ρ • π • v = π • v := smul_eq_of_fixes_supp fun b hb =>
      hfix b (fun h => Finset.disjoint_left.mp hs₁.disjoint_w h hb)
        (fun h => Finset.disjoint_left.mp hd h (by simp [hb]))
    have hs₂ := hs₁.smul hE ρ
    rw [hsfix, hvfix, ← mul_smul, ← mul_smul] at hs₂
    obtain ⟨_, _, _, _, pre, one, hR'⟩ := hR.forward hs₂
      (hd.mono_right (Finset.subset_union_left.trans Finset.subset_union_left))
    obtain ⟨τ, _, _, _, post, hR''⟩ := ih (ρ * π) hR'
    exact ⟨τ, _, _, _, (pre.snoc one).trans post, hR''⟩

private theorem backward (hr : RunG M sem g D σ B D' σ') (hR : Rel M sem t₀ g D σs w σ) :
    ∃ s v, M.PoolReaches σs w s v ∧ Rel M sem t₀ g D' s v σ' := by
  induction hr generalizing σs w with
  | refl => exact ⟨_, _, .refl _ _, hR⟩
  | step hs _ ih =>
    rcases hR.backward hs with ⟨_, hr, _⟩ | ⟨s, v, hstep, hr⟩
    · exact ih hr
    · obtain ⟨_, _, rest, hlast⟩ := ih hr
      exact ⟨_, _, .step hstep rest, hlast⟩

private theorem retire {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml X} (hR : Rel M sem t₀ g D σs w σ) :
    ∃ B D' σ', RunG M sem g D σ B D' σ' ∧ Rel M sem t₀ g D' σs w σ' ∧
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

/-- Decision 30 extends P5 to blocking. Safety forbids the main thread from
stopping. Fresh choices may be renamed and ended threads silently retired. -/
theorem blocked_closed_iff (hE : M.Equivariant)
    {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
    {c : Tree (thrSigF 𝔸 Fml S).R X} {k : Part 𝔸 W Fml} {τ : Tok 𝔸 Fml}
    (hs : M.SafeD sem Q (fun _ => ∅) D c k) (hF : FitsAt sem (Cfg.closed t₀ c k) g (w, τ))
    (hτ : τ.2.2.dom ⊆ D) (ht : t₀ ∈ D) :
    M.withSched.Blocked (run (St.init (Tree.forget c))) w ↔
      BlockedAt M sem (Pool.Env.still X g) D (Cfg.closed t₀ c k) PUnit.unit PUnit.unit := by
  have hinit := Rel.init hs hF hτ ht
  rw [Machine.blocked_run_iff hE]
  constructor
  · rintro ⟨s, v, hr, hb⟩
    obtain ⟨π, _, _, _, hg, hR⟩ := forward hE hr 1 (by rwa [one_smul, one_smul])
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
    obtain ⟨s, v, hr, hR⟩ := backward path hinit
    obtain ⟨_, rfl⟩ := hR.whole_eq fit
    refine ⟨s, v, hr, ?_⟩
    rcases hb with hw | ⟨t, c', p, a, b, κ, hp, eq, he⟩
    · exact .inl (disabled_of_waiting hR.corr hw)
    · obtain ⟨i, _, _, hi⟩ := hR.corr.of_pool hp
      exact .inr ⟨i, a, b, κ, eq ▸ hi, he⟩

variable {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {c c' : Tree (thrSigF 𝔸 Fml S).R X}
  {p : Part 𝔸 W Fml} {h f : W}

/-- An old pool equation holds in the new equality if neither side can block in the tests. -/
theorem lift_equiv (he : EquivS M sem Sp D c c' p)
    (h : NeverBlocks M sem Sp D c p) (h' : NeverBlocks M sem Sp D c' p) :
    MayLe M sem Sp D c c' p ∧ MayLe M sem Sp D c' c p := by
  refine ⟨⟨he.1, ?_⟩, ⟨he.2, ?_⟩⟩
  · exact fun E _ s q t T o hd hs ho hf q' hb => (h E s q t T o hd hs ho hf q' hb).elim
  · exact fun E _ s q t T o hd hs ho hf q' hb => (h' E s q t T o hd hs ho hf q' hb).elim

/-- Test at the stationary environment after extending knowledge with the main id. -/
private theorem block_closed (hE : M.Equivariant)
    (hs : SafeRet M sem D c (h, emp)) (hs' : SafeRet M sem D c' (h, emp))
    (hb : BlockLe M sem (fun _ => ∅) D c c' (h, emp)) (hh : supp h ⊆ D)
    (hf : supp f ⊆ D) (hj : Join h f w) :
    .deadlock ∈ pool M (St.init (Tree.forget c)) w →
      .deadlock ∈ pool M (St.init (Tree.forget c')) w := by
  obtain ⟨t, _⟩ := Infinite.exists_notMem_finset D
  have hi := Finset.subset_insert t D
  have ht := Finset.mem_insert_self t D
  have hk : supp ((h, emp) : Part 𝔸 W Fml) ⊆ insert t D := by
    rw [supp_prod, supp_emp, Finset.union_empty]
    exact hh.trans hi
  have hg : supp ((f, emp) : Part 𝔸 W Fml) ⊆ insert t D := by
    rw [supp_prod, supp_emp, Finset.union_empty]
    exact hf.trans hi
  have fit : FitsAt sem (Cfg.closed t c (h, emp)) (f, emp) (w, emp) :=
    fitsAt_closed ⟨hj, join_emp _⟩
  have hτ := runs_whole_closed (hs.mono hi).supports fit ht hg hk
  rw [← outcomes_run hE, ← outcomes_run hE]
  intro ha
  have hl := (blocked_closed_iff hE (hs.mono hi) fit hτ ht).mp ha
  have hr := hb (Pool.Env.still X (f, emp)) _ PUnit.unit t _ none hi (start_still hg ht hk)
    (stopOk_empty none) ⟨_, fit⟩ PUnit.unit hl
  exact (blocked_closed_iff hE (hs'.mono hi) (fitsAt_closed ⟨hj, join_emp _⟩) hτ ht).mpr hr

private theorem other_closed [Nonempty Fml] (hE : M.Equivariant) (hI : M.NoInvent)
    (hW : NomSepAlg.W1 𝔸 W) (hl : Pool.Le M sem D c c' (h, emp))
    (hh : supp h ⊆ D) (hf : supp f ⊆ D) (hj : Join h f w) :
    ∀ a ∈ pool M (St.init (Tree.forget c)) w, a ≠ .deadlock →
      a ∈ pool M (St.init (Tree.forget c')) w := by
  obtain ⟨O, O', h1, h2, hle⟩ := Pool.Le.out_closed hE hI hW hl hh hf hj
  rw [← legacy_pool hE, legacy] at h1 h2
  split at h1
  · cases h1
  next hn =>
    split at h2
    · cases h2
    rw [← Option.some.inj h1, ← Option.some.inj h2] at hle
    intro a ha ne
    cases a with
    | deadlock => exact (ne rfl).elim
    | fault => exact (hn ha).elim
    | exit r => exact hle (a := some r) ha
    | diverge => exact hle (a := none) ha

/-- D13 for may-inclusion, including blocked runs. -/
theorem mayLe_closed [Nonempty Fml] (hE : M.Equivariant) (hI : M.NoInvent)
    (hW : NomSepAlg.W1 𝔸 W) (hl : MayLe M sem (fun _ => ∅) D c c' (h, emp))
    (hh : supp h ⊆ D) (hf : supp f ⊆ D) (hj : Join h f w) :
    pool M (St.init (Tree.forget c)) w ⊆ pool M (St.init (Tree.forget c')) w := by
  intro a ha
  by_cases hd : a = .deadlock
  · subst a
    exact block_closed hE hl.1.safe hl.1.safe' hl.2 hh hf hj ha
  · exact other_closed hE hI hW hl.1 hh hf hj a ha hd

/-- D13 for the order that puts a deadlock-only outcome set below every set. -/
theorem partialLe_closed [Nonempty Fml] (hE : M.Equivariant) (hI : M.NoInvent)
    (hW : NomSepAlg.W1 𝔸 W) (hl : PartialLe M sem (fun _ => ∅) D c c' (h, emp))
    (hh : supp h ⊆ D) (hf : supp f ⊆ D) (hj : Join h f w) :
    Below (pool M (St.init (Tree.forget c)) w) (pool M (St.init (Tree.forget c')) w) := by
  exact ⟨other_closed hE hI hW hl.1 hh hf hj, block_closed hE hl.1.safe' hl.1.safe hl.2 hh hf hj⟩

omit [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [Nominal 𝔸 X]
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] in
private theorem waiting_kind (ha : AllWaiting σ) {t : 𝔸} {k : (thrSigF 𝔸 Fml S).Kind}
    {v : (thrSigF 𝔸 Fml S).Arg k}
    {κ : (thrSigF 𝔸 Fml S).Ret k → Tree (thrSigF 𝔸 Fml S).R X}
    (h : σ.pool.val t = some (Tree.node ⟨k, v⟩ κ, p)) :
    k = .inr .acquire ∨ k = .inr .join := by
  have hw := ha.2 _ _ _ h
  rw [Tree.forget_node] at hw
  rcases hw with ⟨_, _, he, _⟩ | ⟨_, _, _, he, _⟩
  · exact .inl (Tree.node_kind_eq he)
  · exact .inr (Tree.node_kind_eq he)

omit [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
/-- Waiting is stable under local scheduling. An environment move may change the table. -/
theorem allWaiting_no_step (ha : AllWaiting σ) {t : 𝔸} {N : Finset 𝔸} :
    ¬ Pool.Step M sem σ g t B N σ' := by
  intro hs
  cases hs with
  | ret ht =>
    have hw := waiting_live (ha.2 _ _ _ ht)
    rw [Tree.forget_ret] at hw
    exact hw (ended_ret _)
  | acquire ht hact =>
    obtain ⟨_, _, _, _, _, hl, _⟩ := hact.acquire_inv
    have hw := ha.2 _ _ _ ht
    erw [Tree.forget_node] at hw
    rcases hw with ⟨_, _, he, hh⟩ | ⟨_, _, _, he, _⟩
    · obtain ⟨rfl, _⟩ := Tree.node_mk_inj he
      erw [hl] at hh
      cases hh
    · cases Tree.node_kind_eq he
  | join ht hact =>
    obtain ⟨_, _, _, hj, _⟩ := hact.join_inv
    have hw := ha.2 _ _ _ ht
    erw [Tree.forget_node] at hw
    rcases hw with ⟨_, _, he, _⟩ | ⟨_, _, _, he, hh⟩
    · cases Tree.node_kind_eq he
    · obtain ⟨rfl, _⟩ := Tree.node_mk_inj he
      erw [hj] at hh
      cases hh
  | base ht _ _ _ _ | fork ht _ _ _ _ _ _ _ _ | stop ht _ _ _ | stopRest ht _ _ _ _
  | detach ht _ | newlock ht _ | release ht _ | destroy ht _ =>
    rcases waiting_kind ha ht with e | e <;> cases e

private theorem reaches_done {x : X} (he : M.PoolExits σs w B x w') :
    ∃ s, M.PoolReaches σs w s w' ∧ s.Done x := by
  induction he with
  | done h => exact ⟨_, .refl _ _, h⟩
  | step hs _ ih =>
    obtain ⟨s, hr, h⟩ := ih
    exact ⟨s, .step hs hr, h⟩

/-- Closed total safety with levels and discharged obligations. After *every*
finite prefix of the actual pool with parts, it can reach an empty pool with
a main result, and can neither block nor diverge beside the stationary frame. -/
theorem total_still [Nonempty Fml] (hE : M.Equivariant) (hI : M.NoInvent)
    (hW : NomSepAlg.W1 𝔸 W) {lvl : Fml → ℕ} {Q : Set (X × Part 𝔸 W Fml)}
    {sQ : Finset 𝔸} (hQ : Supports (↑sQ : Set 𝔸) Q)
    (hs : M.SafeDTot True sem lvl (retPost True Q) (fun _ _ => ∅) D c (h, emp) ⊤ ∅)
    (hh : supp h ⊆ D) (ht : t₀ ∈ D) (hj : Join h f w)
    (hr : (sys M sem (Pool.Env.still X (f, emp))).Reach
      (D, Cfg.closed t₀ c (h, emp), PUnit.unit) (D', σ', PUnit.unit)) :
    ¬ BlockedAt M sem (Pool.Env.still X (f, emp)) D' σ' PUnit.unit PUnit.unit ∧
      ¬ DivAt M sem (Pool.Env.still X (f, emp)) D' σ' PUnit.unit PUnit.unit ∧
      ∃ τ x p, Ends M sem (Pool.Env.still X (f, emp)) D' σ' PUnit.unit τ PUnit.unit ∧
        τ.out.val t₀ = some (x, p) := by
  have hsafe : SafeRet M sem D c (h, emp) := hs.safeD.conseq
    (fun _ _ _ => Set.mem_univ _) (fun _ _ ⟨_, he⟩ => he)
  have fit : FitsAt sem (Cfg.closed t₀ c (h, emp)) (f, emp) (w, emp) :=
    fitsAt_closed ⟨hj, join_emp _⟩
  have hτ : (emp : Tok 𝔸 Fml).2.2.dom ⊆ D := Finset.empty_subset _
  have hR := Rel.init hsafe fit hτ ht
  have htr := Machine.run_tripleTotal (M := M) (sem := sem) (lvl := lvl)
    (c := Tree.forget c) (Pre := {h}) trivial hE hW hQ (fun _ he => by
      obtain rfl := Set.mem_singleton_iff.mp he
      exact ⟨D, hh, hs.safeTot⟩)
  have hf := (htr.1 h rfl f w hj).1
  obtain ⟨hd, hb⟩ := htr.2 h rfl f w hj
  obtain ⟨B, path⟩ := reach_still_iff.mp hr
  obtain ⟨s, v, reach, hR'⟩ := backward path hR
  obtain ⟨_, _, hnd, _, _, _, _, hex⟩ := ClosedPoolSafety.total_progress hE hI hf hb hd reach
  refine ⟨?_, fun hdiv => hnd (hR'.poolDiverges (divAt_still_iff.mp hdiv)), ?_⟩
  · rintro ⟨d, τ, z, htail, hfit, hbad⟩
    exact hb ((blocked_closed_iff hE hsafe fit hτ ht).mpr ⟨d, τ, z, hr.trans htail, hfit, hbad⟩)
  obtain ⟨_, r, hx⟩ := reaches_done hex
  obtain ⟨π, _, _, _, run₁, rel₁⟩ := forward hE r 1 (by rwa [one_smul, one_smul])
  have hx' := (St.done_smul (π := π)).mpr hx
  obtain ⟨_, τ, run₂, rel₂, hempty⟩ := rel₁.flush (St.done_iff.mp hx').2
  obtain ⟨p, hp⟩ := rel₂.corr.out_of_done hx' hempty
  exact ⟨τ, _, p, ends_still_iff.mpr ⟨hempty, _, _, run₁.trans run₂⟩, hp⟩

/-- Transfer a total triple across the open may-order. The frame may use
arbitrary names, since the order quantifies over larger knowledge sets. -/
theorem mayLe_total [Nonempty Fml] (hE : M.Equivariant) (hI : M.NoInvent)
    (hW : NomSepAlg.W1 𝔸 W) {P : Set W} {Q : Set (X × W)}
    (he : ∀ h ∈ P, ∃ D, MayLe M sem (fun _ => ∅) D c c' (h, emp))
    (ht : M.withSched.TripleTotal (run (St.init (Tree.forget c'))) P Q) :
    M.withSched.TripleTotal (run (St.init (Tree.forget c))) P Q := by
  apply total_of_subset ht
  intro h hp g w hj
  obtain ⟨D, hd⟩ := he h hp
  let G := D ∪ (supp h ∪ supp g)
  have hs : D ⊆ G := Finset.subset_union_left
  have hm : MayLe M sem (fun _ => ∅) G c c' (h, emp) :=
    ⟨Pool.Le.mono hd.1 hs, fun E _ d q t T o hG => hd.2 E d q t T o (hs.trans hG)⟩
  rw [outcomes_run hE, outcomes_run hE]
  exact mayLe_closed hE hI hW hm (Finset.subset_union_left.trans Finset.subset_union_right)
    (Finset.subset_union_right.trans Finset.subset_union_right) hj

end SSA.DeadlockOutcomes.Proofs
