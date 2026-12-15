module

public import Silmaril.SSA.Krishnaswami.Thread.Total.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/Total.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]

namespace Machine

section Node

variable {M : Machine 𝔸 S W} {X : Type u} [Nominal 𝔸 X]

theorem proof_diverges_node_act {a : S.Act} {κ : S.R a → Tree S.R X} {w : W}
    (h : M.Diverges (Tree.node a κ) w) :
    ∃ B b w', M.ActStep a w B b w' ∧ M.Diverges (κ b) w' := by
  rcases h.unfold with h0 | ⟨B, c₁, w₁, hs, hd⟩
  · exact (Tree.bot_ne_node a κ h0.symm).elim
  obtain ⟨a', κ', O, b, e, hO, hmem, hsub, -, hdis, rfl⟩ := hs
  obtain rfl := Tree.node_act_inj e
  obtain rfl := Tree.node_inj e
  exact ⟨B, b, w₁, ⟨O, hO, hmem, hsub, hdis⟩, hd⟩

theorem proof_blocked_node_act {a : S.Act} {κ : S.R a → Tree S.R X} {w : W}
    (h : M.Blocked (Tree.node a κ) w) :
    M.step a w = some ∅ ∨ ∃ B b w', M.ActStep a w B b w' ∧ M.Blocked (κ b) w' := by
  obtain ⟨c', w', a', κ', hr, hc', hs⟩ := h
  generalize hc : Tree.node a κ = c at hr
  cases hr with
  | refl =>
    obtain rfl := Tree.node_act_inj (hc.trans hc')
    exact Or.inl hs
  | step hstep hr' =>
    obtain ⟨a'', κ'', O, b, e, hO, hmem, hsub, -, hdis, rfl⟩ := hstep
    subst hc
    obtain rfl := Tree.node_act_inj e
    obtain rfl := Tree.node_inj e
    exact Or.inr ⟨_, b, _, ⟨O, hO, hmem, hsub, hdis⟩, _, _, a', κ', hr', hc', hs⟩

theorem proof_not_blocked_ret' {x : X} {w : W} : ¬ M.Blocked (Tree.ret x : Tree S.R X) w := by
  rintro ⟨c', w', a', κ', hr, rfl, -⟩
  generalize hc : (Tree.ret x : Tree S.R X) = c at hr
  generalize hn : Tree.node a' κ' = n at hr
  cases hr with
  | refl => subst hn; exact Tree.ret_ne_node x a' κ' hc
  | step hstep hr' =>
    obtain ⟨a'', κ'', O, b, e, -⟩ := hstep
    subst hc
    exact Tree.ret_ne_node x a'' κ'' e

end Node

variable {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u} [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {tot : Prop} {sem : Fml → Set (Part 𝔸 W Fml)} {lvl : Fml → ℕ}
  {ρ : Type*} {Sf : ρ → SafeRel 𝔸 S W Fml X} {lt : ρ → ρ → Prop}
  {𝒬 : Set (X × Part 𝔸 W Fml)} {D : Finset 𝔸} {σ : St 𝔸 S X}
  {k : W} {Qa Rl : 𝔸 → Fml} {P : Thr 𝔸 → Part 𝔸 W Fml} {Rp : 𝔸 → Part 𝔸 W Fml}
  {xT xL : Part 𝔸 W Fml} {τ : Tok 𝔸 Fml} {Rk : Thr 𝔸 → ρ} {Ob : Thr 𝔸 → Finset ℕ} {μ : Multiset ρ}

theorem GoodAt.proof_ob_of_ended (hSt : M.Stages tot sem lvl Sf lt) (htot : tot)
    (hG : GoodAt tot sem lvl Sf 𝒬 D σ k Qa Rl P Rp xT xL τ Rk Ob) {j : Thr 𝔸}
    {t : Tree (thrSig 𝔸 S).R X} (ht : σ.tree j = some t) (he : Ended t) : Ob j = ∅ := by
  obtain ⟨_, -, hF⟩ := hSt.unfold _ _ _ _ _ _ _ _ (hG.safe j t ht)
  rcases he with ⟨x, rfl⟩ | ⟨κ, rfl⟩
  · have h := hF.ret x rfl
    cases j with
    | inl a => exact absurd h (Set.notMem_empty _)
    | inr u => exact h.2 htot
  · have h := hF.stop κ rfl
    cases j with
    | inl a => exact h.2 htot
    | inr u => exact absurd h (Set.notMem_empty _)

theorem GoodAt.proof_waits (hSt : M.Stages tot sem lvl Sf lt) (htot : tot)
    (hG : GoodAt tot sem lvl Sf 𝒬 D σ k Qa Rl P Rp xT xL τ Rk Ob) {i : Thr 𝔸}
    {t : Tree (thrSig 𝔸 S).R X} (ht : σ.tree i = some t) (hne : ¬ Ended t)
    (hnen : ¬ σ.EnabledT t) :
    ∃ n, Below n (thrLvl lvl Qa i) (Ob i) ∧ Awaited lvl σ Qa Ob n := by
  obtain ⟨_, -, hF⟩ := hSt.unfold _ _ _ _ _ _ _ _ (hG.safe i t ht)
  have hi : i ∈ σ.threads := St.mem_threads.2 ⟨t, ht⟩
  obtain ⟨r, e, hr, hre, hie⟩ := hG.focus hi
  rcases thr_cases t with rfl | ⟨x, rfl⟩ | ⟨k₀, v, κ, rfl⟩ | ⟨κ, rfl⟩ | ⟨κ, rfl⟩ | ⟨a, κ, rfl⟩ |
    ⟨a, κ, rfl⟩ | ⟨κ, rfl⟩ | ⟨ℓ, κ, rfl⟩ | ⟨ℓ, κ, rfl⟩ | ⟨ℓ, κ, rfl⟩
  · exact (hF.bot rfl htot).elim
  · exact (hne (ended_ret x)).elim
  · exact (hnen (St.enabledT_node σ (by intro h; cases h) (by intro h; cases h)
      (by intro h; cases h))).elim
  · exact (hnen (St.enabledT_node σ (by intro h; cases h) (by intro h; cases h)
      (by intro h; cases h))).elim
  · exact (hne (ended_stop κ)).elim
  · obtain ⟨Qf, p₀, hj, hb, -⟩ := hF.join a κ rfl
    have hsub := Sub.trans (Sub.of_join_right hj) (Sub.of_join_left hie)
    obtain ⟨hmode, rfl⟩ := hG.hdl_of_sub hsub
    have hw : σ.JoinWait a := by
      by_contra h
      exact hnen (St.enabledT_join_iff.2 h)
    obtain ⟨-, ta, hta, hnea⟩ := St.joinWait_iff.1 hw
    exact ⟨_, hb htot, Or.inl ⟨a, ta, hta, hnea, rfl⟩⟩
  · exact (hnen (St.enabledT_node σ (by intro h; cases h) (by intro h; cases h)
      (by intro h; cases h))).elim
  · exact (hnen (St.enabledT_node σ (by intro h; cases h) (by intro h; cases h)
      (by intro h; cases h))).elim
  · obtain ⟨cl, p₀, -, hj, hb, -⟩ := hF.acquire ℓ κ rfl
    have hsub := Sub.trans (Sub.of_join_right hj) (Sub.of_join_left hie)
    obtain ⟨s, hs, hfml, -, hτℓ⟩ := hG.cell_of_sub hsub
    have hheld : σ.lk.val ℓ = some LockSt.held := by
      by_contra h
      exact hnen (St.enabledT_acquire_iff.2 h)
    obtain rfl : s = LockSt.held := Option.some.inj (hs.symm.trans hheld)
    have hτ : ((k, τ) : Part 𝔸 W Fml).2.2.1.val ℓ = some (LCell.full true (Rl ℓ)) := by
      rw [hτℓ]
      simp
    refine ⟨_, hb htot, Or.inr ?_⟩
    rcases held_of_join hG.whole hτ rfl with ⟨c', hc', hh', hf'⟩ | ⟨c', hc', hh', -⟩
    · obtain ⟨j, hjT, c'', hc'', hh'', hf''⟩ := BigJoin.held hG.threads hc' hh'
      obtain ⟨tj, htj⟩ := St.mem_threads.1 hjT
      have hmem : lvl cl.fml ∈ Ob j := by
        have := (hG.heldInv htot j hjT).mem hc'' hh''
        rwa [hf'', hf', LCell.full_fml, ← hfml] at this
      refine ⟨j, tj, htj, fun he => ?_, hmem⟩
      rw [hG.proof_ob_of_ended hSt htot htj he] at hmem
      exact absurd hmem (Finset.notMem_empty _)
    · obtain ⟨ℓ', -, c'', hc'', hh'', -⟩ := BigJoin.held hG.locks hc' hh'
      rw [hG.lockNoHeld htot ℓ' ℓ c'' hc''] at hh''
      cases hh''
  · exact (hnen (St.enabledT_node σ (by intro h; cases h) (by intro h; cases h)
      (by intro h; cases h))).elim
  · exact (hnen (St.enabledT_node σ (by intro h; cases h) (by intro h; cases h)
      (by intro h; cases h))).elim

theorem GoodAt.proof_enabled_nonempty (hSt : M.Stages tot sem lvl Sf lt) (htot : tot)
    (hG : GoodAt tot sem lvl Sf 𝒬 D σ k Qa Rl P Rp xT xL τ Rk Ob) (hnd : ¬ ∃ x, σ.Done x) :
    σ.enabled.Nonempty := by
  by_contra hemp
  have hno : ∀ i t, σ.tree i = some t → ¬ σ.EnabledT t := fun i t ht hen =>
    hemp ⟨i, St.mem_enabled.2 ⟨t, ht, hen⟩⟩
  have hdesc : ∀ n, ¬ Awaited lvl σ Qa Ob n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      rintro (⟨a, ta, hta, hnea, rfl⟩ | ⟨j, tj, htj, hnej, hmem⟩)
      · obtain ⟨n', hb, hw⟩ := hG.proof_waits hSt htot hta hnea (hno _ _ hta)
        exact ih n' (WithTop.coe_lt_coe.1 hb.1) hw
      · obtain ⟨n', hb, hw⟩ := hG.proof_waits hSt htot htj hnej (hno _ _ htj)
        exact ih n' (hb.2 n hmem) hw
  have hall : ∀ i t, σ.tree i = some t → Ended t := by
    intro i t ht
    by_contra hne
    obtain ⟨n, -, hw⟩ := hG.proof_waits hSt htot ht hne (hno i t ht)
    exact hdesc n hw
  have hmain := hall Thr.main _ (St.tree_main σ)
  obtain ⟨_, -, hF⟩ := hSt.unfold _ _ _ _ _ _ _ _ (hG.safe Thr.main _ (St.tree_main σ))
  rcases hmain with ⟨x, hx⟩ | ⟨κ, hκ⟩
  · exact hnd ⟨x, St.done_iff.2 ⟨by rw [St.tree_main, hx], hall⟩⟩
  · exact absurd (hF.stop κ hκ) (Set.notMem_empty _)

theorem proof_retIf_total {p : Prop} {σ' : St 𝔸 S X} {w : W} :
    ¬ M.withSched.Diverges ((retIf p σ').bind fun σ' =>
        (Tree.ret (Sum.inr σ') : Tree (schedSig 𝔸 S).R (X ⊕ St 𝔸 S X))) w ∧
      ¬ M.withSched.Blocked ((retIf p σ').bind fun σ' =>
        (Tree.ret (Sum.inr σ') : Tree (schedSig 𝔸 S).R (X ⊕ St 𝔸 S X))) w := by
  by_cases hp : p
  · rw [retIf_pos hp, Tree.ret_bind]
    exact ⟨not_diverges_ret _, proof_not_blocked_ret'⟩
  · rw [retIf_neg hp]
    unfold abort
    rw [Tree.bind_node]
    constructor
    · intro h
      obtain ⟨B, b, w', ⟨O, hO, -⟩, -⟩ := proof_diverges_node_act h
      cases hO
    · intro h
      rcases proof_blocked_node_act h with h | ⟨B, b, w', ⟨O, hO, -⟩, -⟩
      · cases h
      · cases hO

theorem proof_node_ret_total {Y : Type u} [Nominal 𝔸 Y] {a : (schedSig 𝔸 S).Act}
    {f : (schedSig 𝔸 S).R a → Y} {w : W} (hne : M.withSched.step a w ≠ some ∅) :
    ¬ M.withSched.Diverges (Tree.node a fun b => Tree.ret (f b)) w ∧
      ¬ M.withSched.Blocked (Tree.node a fun b => Tree.ret (f b)) w := by
  constructor
  · intro h
    obtain ⟨B, b, w', -, hd⟩ := proof_diverges_node_act h
    exact not_diverges_ret _ hd
  · intro h
    rcases proof_blocked_node_act h with h | ⟨B, b, w', -, hb⟩
    · exact hne h
    · exact proof_not_blocked_ret' hb

omit [∀ k, Nominal 𝔸 (S.Arg k)] in
theorem proof_fresh_ne_empty (w : W) :
    M.withSched.step ⟨.inr .fresh, PUnit.unit⟩ w ≠ some ∅ := by
  intro h
  obtain ⟨l, hl⟩ := Infinite.exists_notMem_finset (supp (𝔸 := 𝔸) w)
  have hmem : Res.mk {l} (l, w) ∈ newSet (𝔸 := 𝔸) w := ⟨l, hl, rfl⟩
  have h' : newSet (𝔸 := 𝔸) w = ∅ := Option.some.inj h
  rw [h'] at hmem
  exact hmem

theorem proof_turn_base_total {i : Thr 𝔸} {k₀ : S.Kind} {v : S.Arg k₀}
    {κ : (thrSig 𝔸 S).R ⟨.inl k₀, v⟩ → Tree (thrSig 𝔸 S).R X}
    (ht : σ.tree i = some (Tree.node ⟨.inl k₀, v⟩ κ)) {w : W}
    (hne : M.step ⟨k₀, v⟩ w ≠ some ∅) :
    ¬ M.withSched.Diverges ((SSA.step σ i).bind fun σ' =>
        (Tree.ret (Sum.inr σ') : Tree (schedSig 𝔸 S).R (X ⊕ St 𝔸 S X))) w ∧
      ¬ M.withSched.Blocked ((SSA.step σ i).bind fun σ' =>
        (Tree.ret (Sum.inr σ') : Tree (schedSig 𝔸 S).R (X ⊕ St 𝔸 S X))) w := by
  rw [step_node ht, stepNode_base, Tree.bind_node]
  simp only [Tree.ret_bind]
  exact proof_node_ret_total hne

theorem GoodAt.proof_turn_total (hSt : M.Stages tot sem lvl Sf lt) (htot : tot)
    (hG : GoodAt tot sem lvl Sf 𝒬 D σ k Qa Rl P Rp xT xL τ Rk Ob) {i : Thr 𝔸}
    (hen : σ.Enabled i) {g w : W} (hj : Join k g w) :
    ¬ M.withSched.Diverges ((SSA.step σ i).bind fun σ' =>
        (Tree.ret (Sum.inr σ') : Tree (schedSig 𝔸 S).R (X ⊕ St 𝔸 S X))) w ∧
      ¬ M.withSched.Blocked ((SSA.step σ i).bind fun σ' =>
        (Tree.ret (Sum.inr σ') : Tree (schedSig 𝔸 S).R (X ⊕ St 𝔸 S X))) w := by
  obtain ⟨t, ht, hent⟩ := hen
  have hi : i ∈ σ.threads := St.mem_threads.2 ⟨t, ht⟩
  obtain ⟨_, -, hF⟩ := hSt.unfold _ _ _ _ _ _ _ _ (hG.safe i t ht)
  rcases thr_cases t with rfl | ⟨x, rfl⟩ | ⟨k₀, v, κ, rfl⟩ | ⟨κ, rfl⟩ | ⟨κ, rfl⟩ | ⟨a, κ, rfl⟩ |
    ⟨a, κ, rfl⟩ | ⟨κ, rfl⟩ | ⟨ℓ, κ, rfl⟩ | ⟨ℓ, κ, rfl⟩ | ⟨ℓ, κ, rfl⟩
  · exact (hF.bot rfl htot).elim
  · exact (hent.1 (ended_ret x)).elim
  · obtain ⟨r, e, hr, hre, hie⟩ := hG.focus hi
    obtain ⟨g', hg', hw⟩ := join_assoc hie.1 hj
    exact proof_turn_base_total ht ((hF.base k₀ v κ rfl g' w hw).2.1 htot)
  · rw [step_node ht, stepNode_fork, Tree.bind_node]
    simp only [Tree.ret_bind]
    exact proof_node_ret_total (proof_fresh_ne_empty w)
  · exact (hent.1 (ended_stop κ)).elim
  · rw [step_node ht, stepNode_join]
    exact proof_retIf_total
  · rw [step_node ht, stepNode_detach]
    exact proof_retIf_total
  · rw [step_node ht, stepNode_newlock, Tree.bind_node]
    simp only [Tree.ret_bind]
    exact proof_node_ret_total (proof_fresh_ne_empty w)
  · rw [step_node ht, stepNode_acquire]
    exact proof_retIf_total
  · rw [step_node ht, stepNode_release]
    exact proof_retIf_total
  · rw [step_node ht, stepNode_destroy]
    exact proof_retIf_total

theorem GoodPool.proof_body_total (hSt : M.Stages tot sem lvl Sf lt) (htot : tot)
    (hG : GoodPool tot sem lvl Sf 𝒬 μ D σ k) {g w : W} (hj : Join k g w) :
    ¬ M.withSched.Diverges (body σ) w ∧ ¬ M.withSched.Blocked (body σ) w := by
  obtain ⟨Qa, Rl, P, Rp, xT, xL, τ, Rk, Ob, hG, -⟩ := hG
  by_cases hdone : ∃ x, σ.Done x
  · obtain ⟨x, hx⟩ := hdone
    rw [body_done hx]
    exact ⟨not_diverges_ret _, proof_not_blocked_ret'⟩
  · rw [body_pick hdone]
    have hturn : ∀ B (b : Thr 𝔸) w',
        M.withSched.ActStep ⟨.inr .pick, ⟨σ.enabled⟩⟩ w B b w' → w' = w ∧ σ.Enabled b := by
      rintro B b w' ⟨O, hO, hmem, hsub, -⟩
      obtain rfl : pickSet ⟨σ.enabled⟩ w = O := Option.some.inj hO
      obtain ⟨i, hi, heq⟩ := hmem
      obtain ⟨e, rfl⟩ := res_eq_empty heq hsub
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      exact ⟨rfl, St.mem_enabled.1 hi⟩
    constructor
    · intro h
      obtain ⟨B, b, w', hs, hd⟩ := proof_diverges_node_act h
      obtain ⟨rfl, hen⟩ := hturn B b w' hs
      exact (hG.proof_turn_total hSt htot hen hj).1 hd
    · intro h
      rcases proof_blocked_node_act h with h | ⟨B, b, w', hs, hb⟩
      · obtain ⟨i, hi⟩ := hG.proof_enabled_nonempty hSt htot hdone
        have hmem : Res.mk ∅ (i, w) ∈ pickSet (𝔸 := 𝔸) ⟨σ.enabled⟩ w := ⟨i, hi, rfl⟩
        have h' : pickSet (𝔸 := 𝔸) ⟨σ.enabled⟩ w = ∅ := Option.some.inj h
        rw [h'] at hmem
        exact hmem
      · obtain ⟨rfl, hen⟩ := hturn B b w' hs
        exact (hG.proof_turn_total hSt htot hen hj).2 hb

theorem GoodPool.proof_run_total (hSt : M.Stages tot sem lvl Sf lt) (htot : tot) (hlt : WellFounded lt)
    (hE : M.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W) (hG : GoodPool tot sem lvl Sf 𝒬 μ D σ k)
    {g w : W} (hj : Join k g w) :
    ¬ M.withSched.Diverges (run σ) w ∧ ¬ M.withSched.Blocked (run σ) w :=
  Safe.dagger_total (withSched_equivariant hE) (c := body) (sc := ∅)
    (fun π _ σ => smul_body π σ) (wellFounded_transGen_cutExpand lt hlt) (Q := plus 𝒬)
    (J := fun μ => {y | ∃ D, GoodPool tot sem lvl Sf 𝒬 μ D y.1 y.2})
    (fun _ _ _ ⟨D, hG⟩ => ⟨D, (hG.body_safe hSt hW1).conseq fun D' =>
      sumPost_mono _ fun _ ⟨μ', hμ, h⟩ => ⟨μ', hμ, D', h⟩⟩)
    (fun _ _ _ ⟨_, hG⟩ _ _ hj => hG.proof_body_total hSt htot hj) ⟨D, hG⟩ hj

theorem proof_run_tripleTotal [Nonempty Fml] (htot : tot) (hE : M.Equivariant)
    (hW1 : NomSepAlg.W1 𝔸 W) {s𝒬 : Finset 𝔸} (h𝒬 : Supports (↑s𝒬 : Set 𝔸) 𝒬) {Pre : Set W}
    {c : Tree (thrSig 𝔸 S).R X}
    (H : ∀ h ∈ Pre, ∃ D, supp h ⊆ D ∧
      M.SafeTot tot sem lvl (retPost tot 𝒬) (fun _ _ => ∅) D c ((h, emp) : Part 𝔸 W Fml) ⊤ ∅) :
    M.withSched.TripleTotal (run (St.init c)) Pre (plus 𝒬) := by
  have hSt := stages_safeTO (M := M) (tot := tot) (sem := sem) (lvl := lvl) (X := X)
  refine ⟨run_triple hSt hE hW1 h𝒬 fun h hh => ?_, fun h hh g w hj => ?_⟩
  · obtain ⟨D, hD, α, hs⟩ := H h hh
    exact ⟨D, α, hD, hs⟩
  · obtain ⟨D, hD, α, hs⟩ := H h hh
    obtain ⟨μ, hG⟩ := goodPool_init hSt hs hD
    exact hG.proof_run_total hSt htot wellFounded_lt hE hW1 hj

end Machine

end SSA
