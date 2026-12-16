module

public import Silmaril.SSA.Krishnaswami9BA.Thread.UnitPred.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolAdequacy.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/UnitOut.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

public section

universe u

namespace SSA

open Nom SepAlg Machine

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u} [∀ k, Nominal 𝔸 (S.Arg k)]
  [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]

variable {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)} {t₀ : 𝔸} {g : Part 𝔸 W Fml}
  {D : Finset 𝔸} {w : W} {c c' : Tree (thrSigF 𝔸 Fml S).R X}

omit [Nominal 𝔸 X] [∀ k, Nominal 𝔸 (S.Arg k)] in
theorem Step.proof_keeps_main {σ σ' : Cfg 𝔸 S W Fml X} {s : 𝔸} {B N : Finset 𝔸}
    (h : Step M sem σ g s B N σ') (htok : σ.tok.val t₀ = none)
    (hm : t₀ ∈ σ.pool.dom ∨ t₀ ∈ σ.out.dom) :
    σ'.tok.val t₀ = none ∧ (t₀ ∈ σ'.pool.dom ∨ t₀ ∈ σ'.out.dom) := by
  have hne : ∀ a, a ∉ σ.pool.dom → a ∉ σ.out.dom → t₀ ≠ a := by
    rintro a h1 h2 rfl
    exact hm.elim h1 h2
  cases h <;>
    simp_all [Cfg.setThr, Cfg.withTbl, Cfg.dropThr, Cfg.putOut, Cfg.setRest, Cfg.setTok,
      Cfg.dropTok, FMap.val_erase] <;>
    first
      | tauto
      | (by_cases e : t₀ = s <;> simp_all)

omit [Nominal 𝔸 X] [∀ k, Nominal 𝔸 (S.Arg k)] in
theorem proof_reach_still_main {u u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × PUnit.{u + 1}}
    (h : (sys M sem (Env.still X g)).Reach u u') (hF : Fits sem u.2.1 g)
    (htok : u.2.1.tok.val t₀ = none) (hm : t₀ ∈ u.2.1.pool.dom ∨ t₀ ∈ u.2.1.out.dom) :
    Fits sem u'.2.1 g ∧ u'.2.1.tok.val t₀ = none ∧
      (t₀ ∈ u'.2.1.pool.dom ∨ t₀ ∈ u'.2.1.out.dom) := by
  induction h with
  | refl => exact ⟨hF, htok, hm⟩
  | tail _ hbc ih =>
    obtain ⟨ihF, ihtok, ihm⟩ := ih
    rcases hbc with hs | ⟨acc, hmv⟩
    · obtain ⟨hFz, hst, hd⟩ := hs
      exact ⟨hst.fits ihF, hst.proof_keeps_main ihtok ihm⟩
    · obtain ⟨hFz, hmv, hm, hfit, hd⟩ := hmv
      exact hmv.elim

theorem NbU.proof_out_nonempty [Nonempty Fml] (hE : M.Equivariant) (hI : M.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) {h g₀ : W}
    (hs : SafeRetRev M sem D c ((h, emp) : Part 𝔸 W Fml))
    (hn : NbU M sem (fun _ => ∅) D c ((h, emp) : Part 𝔸 W Fml)) (hh : supp h ⊆ D)
    (hg : supp g₀ ⊆ D) (hj : Join h g₀ w) :
    ∃ O, M.withSched.out (run (St.init (Tree.forget c))) w = some O ∧ O.Nonempty := by
  obtain ⟨t₀, -⟩ := Infinite.exists_notMem_finset (∅ : Finset 𝔸)
  have hD : D ⊆ insert t₀ D := Finset.subset_insert _ _
  have ht₀ : t₀ ∈ insert t₀ D := Finset.mem_insert_self _ _
  have hk : supp ((h, emp) : Part 𝔸 W Fml) ⊆ insert t₀ D := by
    rw [supp_prod, supp_emp, Finset.union_empty]
    exact hh.trans hD
  have hg' : supp ((g₀, emp) : Part 𝔸 W Fml) ⊆ insert t₀ D := by
    rw [supp_prod, supp_emp, Finset.union_empty]
    exact hg.trans hD
  have hF : FitsAt sem (Cfg.one ⟨FMap.empty, FMap.empty⟩ t₀ c ((h, emp) : Part 𝔸 W Fml) none)
      ((g₀, emp) : Part 𝔸 W Fml) (w, (emp : Tok 𝔸 Fml)) :=
    fitsAt_closed (t₀ := t₀) (c := c) (k := ((h, emp) : Part 𝔸 W Fml))
      (g := ((g₀, emp) : Part 𝔸 W Fml)) ⟨hj, join_emp _⟩
  have hs' : SafeRetRev M sem (insert t₀ D) c ((h, emp) : Part 𝔸 W Fml) := hs.mono hD
  have hw := supp_whole_closed hs'.supports hF ht₀ hg' hk
  have hτ := runs_whole_closed hs'.supports hF ht₀ hg' hk
  refine ⟨_, out_eq_some (safeD_not_faultsRev hE hW1 hs hh hj), ?_⟩
  rcases hn (Env.still X ((g₀, emp) : Part 𝔸 W Fml)) (insert t₀ D) PUnit.unit t₀ _ none hD
    (start_still hg' ht₀ hk) (stopOk_empty none) ⟨_, hF⟩ PUnit.unit
    ⟨_, _, Relation.ReflTransGen.refl⟩ with ⟨σ', he⟩ | hd
  · obtain ⟨h0, D', hr⟩ := id he
    obtain ⟨hF', -, hm⟩ := proof_reach_still_main (t₀ := t₀) hr ⟨_, hF⟩ rfl
      (Or.inl (by simp [Cfg.one]))
    have hm' : t₀ ∈ σ'.out.dom := hm.resolve_left fun hc => by
      have hc' : t₀ ∈ σ'.pool.dom := hc
      rw [h0] at hc'
      exact Finset.notMem_empty _ hc'
    obtain ⟨⟨x, p⟩, hout⟩ := FMap.mem_dom_iff.1 hm'
    obtain ⟨⟨w', τ'⟩, hz⟩ := hF'
    exact ⟨some _, Or.inl ⟨_, (exitsTo_closed_iff_endsRev hE hI hs' hF hτ ht₀ hw).2
      ⟨σ', x, p, w', τ', he, hout, hz, rfl⟩, rfl⟩⟩
  · exact ⟨none, Or.inr ⟨(diverges_closed_iff_divAtRev hE hs' hF hτ ht₀).2 hd, rfl⟩⟩

theorem RoU.proof_out_eq [Nonempty Fml] (hE : M.Equivariant) (hI : M.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) {h g₀ : W}
    (hr : RoU M sem (fun _ => ∅) D c ((h, emp) : Part 𝔸 W Fml)) (hh : supp h ⊆ D)
    (hg : supp g₀ ⊆ D) (hj : Join h g₀ w) :
    ((∃ x : X, M.withSched.out (run (St.init (Tree.forget c))) w =
        M.withSched.out (run (St.init (Tree.forget (Tree.ret x :
          Tree (thrSigF 𝔸 Fml S).R X)))) w) ∨
      M.withSched.out (run (St.init (Tree.forget c))) w =
        M.withSched.out (run (St.init (Tree.forget (⊥ : Tree (thrSigF 𝔸 Fml S).R X)))) w) ∧
      ¬ M.withSched.Faults (run (St.init (Tree.forget c))) w := by
  rcases hr with ⟨x, hx⟩ | h0
  · obtain ⟨h1, h2⟩ := EquivRev.out_closed hE hI hW1 hx hh hg hj
    exact ⟨Or.inl ⟨x, h1⟩, h2⟩
  · obtain ⟨h1, h2⟩ := EquivRev.out_closed hE hI hW1 h0 hh hg hj
    exact ⟨Or.inr h1, h2⟩

section One

variable {c₁ : Tree (thrSig 𝔸 S).R X} {σ' : St 𝔸 S X} {w' : W} {B : Finset 𝔸}

theorem proof_not_poolStep_init (hc : HasSupp c₁) (hn : ∀ a κ, c₁ ≠ Tree.node a κ) :
    ¬ PoolStep M (St.init c₁) w B σ' w' := fun h => by
  have key : ∀ {i : Thr 𝔸} {a : (thrSig 𝔸 S).Act}
      {κ : (thrSig 𝔸 S).R a → Tree (thrSig 𝔸 S).R X},
      (St.init c₁).tree i = some (Tree.node a κ) → False := fun {i a κ} ht => by
    have hi : i ∈ (St.init c₁).threads := St.mem_threads.2 ⟨_, ht⟩
    rw [St.threads_init, Finset.mem_singleton] at hi
    subst hi
    rw [St.tree_init_main hc] at ht
    exact hn a κ (Option.some.inj ht)
  cases h <;> exact key (by assumption)

theorem proof_not_poolFault_init (hc : HasSupp c₁) (hn : ∀ a κ, c₁ ≠ Tree.node a κ) :
    ¬ PoolFault M (St.init c₁) w := fun h => by
  have key : ∀ {i : Thr 𝔸} {a : (thrSig 𝔸 S).Act}
      {κ : (thrSig 𝔸 S).R a → Tree (thrSig 𝔸 S).R X},
      (St.init c₁).tree i = some (Tree.node a κ) → False := fun {i a κ} ht => by
    have hi : i ∈ (St.init c₁).threads := St.mem_threads.2 ⟨_, ht⟩
    rw [St.threads_init, Finset.mem_singleton] at hi
    subst hi
    rw [St.tree_init_main hc] at ht
    exact hn a κ (Option.some.inj ht)
  cases h <;> exact key (by assumption)

theorem proof_not_faults_init (hE : M.Equivariant) (hc : HasSupp c₁)
    (hn : ∀ a κ, c₁ ≠ Tree.node a κ) : ¬ M.withSched.Faults (run (St.init c₁)) w := fun h => by
  obtain ⟨σ₁, w₁, hr, hf⟩ := (faults_run_iff hE).1 h
  cases hr with
  | refl => exact proof_not_poolFault_init hc hn hf
  | step hs _ => exact proof_not_poolStep_init hc hn hs

theorem proof_out_sched_ret (hE : M.Equivariant) (x : X) (w : W) :
    M.withSched.out (run (St.init (Tree.ret x : Tree (thrSig 𝔸 S).R X))) w =
      some {some (Res.mk ∅ (x, w))} := by
  have hc : HasSupp (Tree.ret x : Tree (thrSig 𝔸 S).R X) :=
    ⟨supp x, fun π hπ => by rw [Tree.smul_ret, supp_supports x π hπ]⟩
  have hn : ∀ (a : (thrSig 𝔸 S).Act) (κ : (thrSig 𝔸 S).R a → Tree (thrSig 𝔸 S).R X),
      (Tree.ret x : Tree (thrSig 𝔸 S).R X) ≠ Tree.node a κ := fun a κ => Tree.ret_ne_node x a κ
  have hd : (St.init (Tree.ret x : Tree (thrSig 𝔸 S).R X)).Done x :=
    St.done_iff.2 ⟨St.tree_init_main hc, fun i t ht => by
      have hi : i ∈ (St.init (Tree.ret x : Tree (thrSig 𝔸 S).R X)).threads :=
        St.mem_threads.2 ⟨_, ht⟩
      rw [St.threads_init, Finset.mem_singleton] at hi
      subst hi
      rw [St.tree_init_main hc] at ht
      obtain rfl := Option.some.inj ht
      exact ended_ret x⟩
  rw [out_eq_some (proof_not_faults_init hE hc hn)]
  refine congrArg some (Set.ext fun o => ⟨?_, ?_⟩)
  · rintro (⟨r, hr, rfl⟩ | ⟨hdiv, rfl⟩)
    · obtain ⟨B, x', w', hx, rfl⟩ := (exitsTo_run_iff hE).1 hr
      cases hx with
      | done hd' =>
        obtain rfl := hd.unique hd'
        rfl
      | step hs _ => exact (proof_not_poolStep_init hc hn hs).elim
    · obtain ⟨𝓓, h0, hstep⟩ := (diverges_run_iff hE).1 hdiv
      rcases hstep _ _ h0 with ⟨i, hi⟩ | ⟨B, σ₁, w₁, hs, -⟩
      · have hi' : i ∈ (St.init (Tree.ret x : Tree (thrSig 𝔸 S).R X)).threads :=
          St.mem_threads.2 ⟨_, hi⟩
        rw [St.threads_init, Finset.mem_singleton] at hi'
        subst hi'
        rw [St.tree_init_main hc] at hi
        exact (Tree.bot_ne_ret x (Option.some.inj hi).symm).elim
      · exact (proof_not_poolStep_init hc hn hs).elim
  · rintro rfl
    exact Or.inl ⟨_, (exitsTo_run_iff hE).2 ⟨∅, x, w, PoolExits.done hd, rfl⟩, rfl⟩

theorem proof_out_sched_bot (hE : M.Equivariant) (w : W) :
    M.withSched.out (run (St.init (⊥ : Tree (thrSig 𝔸 S).R X))) w = some {none} := by
  have hc : HasSupp (⊥ : Tree (thrSig 𝔸 S).R X) :=
    ⟨∅, fun π _ => Tree.smul_bot π⟩
  have hn : ∀ (a : (thrSig 𝔸 S).Act) (κ : (thrSig 𝔸 S).R a → Tree (thrSig 𝔸 S).R X),
      (⊥ : Tree (thrSig 𝔸 S).R X) ≠ Tree.node a κ := fun a κ => Tree.bot_ne_node a κ
  rw [out_eq_some (proof_not_faults_init hE hc hn)]
  refine congrArg some (Set.ext fun o => ⟨?_, ?_⟩)
  · rintro (⟨r, hr, rfl⟩ | ⟨-, rfl⟩)
    · obtain ⟨B, x', w', hx, rfl⟩ := (exitsTo_run_iff hE).1 hr
      cases hx with
      | done hd' =>
        have h1 := (St.done_iff.1 hd').1
        rw [St.tree_init_main hc] at h1
        exact (Tree.bot_ne_ret x' (Option.some.inj h1)).elim
      | step hs _ => exact (proof_not_poolStep_init hc hn hs).elim
    · rfl
  · rintro rfl
    exact Or.inr ⟨(diverges_run_iff hE).2 ⟨fun σ _ => σ = St.init ⊥, rfl, fun σ _ e =>
      Or.inl ⟨Thr.main, by rw [e, St.tree_init_main hc]⟩⟩, rfl⟩

theorem RoU.proof_out_one [Nonempty Fml] (hE : M.Equivariant) (hI : M.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) {h g₀ : W}
    (hr : RoU M sem (fun _ => ∅) D c ((h, emp) : Part 𝔸 W Fml)) (hh : supp h ⊆ D)
    (hg : supp g₀ ⊆ D) (hj : Join h g₀ w) :
    (∃ x : X, M.withSched.out (run (St.init (Tree.forget c))) w =
        some {some (Res.mk ∅ (x, w))}) ∨
      M.withSched.out (run (St.init (Tree.forget c))) w = some {none} := by
  rcases (RoU.proof_out_eq hE hI hW1 hr hh hg hj).1 with ⟨x, hx⟩ | h0
  · rw [Tree.forget_ret] at hx
    exact Or.inl ⟨x, hx.trans (proof_out_sched_ret hE x w)⟩
  · rw [Tree.forget_bot] at h0
    exact Or.inr (h0.trans (proof_out_sched_bot hE w))

end One

end Pool

end SSA
