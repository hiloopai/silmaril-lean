module

public import Silmaril.SSA.Krishnaswami9BA.Thread.UnitDeadlock.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/UnitDeadlock.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

public section

universe u

namespace SSA

open Nom SepAlg Machine

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]

variable {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D : Finset 𝔸}
  {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}

section Shape

omit [DecidableEq 𝔸] [Infinite 𝔸] [Nominal 𝔸 Fml] [∀ k, Nominal 𝔸 (S.Arg k)]
  [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
theorem AtForkJoin.proof_intro {ℓ : 𝔸} {P Q : Fml}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .fork, (P, Q)⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    (hc : ∃ (ℓ' : 𝔸)
      (κc : (thrSigF 𝔸 Fml S).R ⟨.inr .acquire, ℓ'⟩ → Tree (thrSigF 𝔸 Fml S).R X),
      ℓ' = ℓ ∧ κ (Sum.inr PUnit.unit) = Tree.node ⟨.inr .acquire, ℓ'⟩ κc)
    (hj : ∀ a : 𝔸, ∃ (a' : 𝔸)
      (κj : (thrSigF 𝔸 Fml S).R ⟨.inr .join, a'⟩ → Tree (thrSigF 𝔸 Fml S).R X),
      a' = a ∧ κ (Sum.inl a) = Tree.node ⟨.inr .join, a'⟩ κj) :
    AtForkJoin 𝔸 S Fml X ℓ (Tree.node ⟨.inr .fork, (P, Q)⟩ κ) := by
  obtain ⟨ℓ', κc, rfl, hc⟩ := hc
  refine ⟨P, Q, κ, rfl, ⟨κc, hc⟩, fun a => ?_⟩
  obtain ⟨a', κj, rfl, hj⟩ := hj a
  exact ⟨κj, hj⟩

end Shape

section Runs

variable {σ σ' : Cfg 𝔸 S W Fml X} {g : Part 𝔸 W Fml} {t s : 𝔸} {B N : Finset 𝔸} {n : ℕ}

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [∀ k, Nominal 𝔸 (S.Arg k)]
  [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
theorem Stage.proof_mem (h : Stage t n σ) : t ∈ σ.pool.dom := by
  match n, h with
  | 0, ⟨hd, _⟩ => rw [hd]; exact Finset.mem_singleton_self t
  | 1, ⟨hd, _⟩ => rw [hd]; exact Finset.mem_singleton_self t
  | 2, ⟨hd, _⟩ => rw [hd]; exact Finset.mem_singleton_self t
  | 3, ⟨a, ℓ, κc, κj, pc, pp, R, Q, _, _, _, ht, _, _⟩ => exact FMap.mem_dom_of_eq_some ht

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [∀ k, Nominal 𝔸 (S.Arg k)]
  [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
theorem Stage.proof_not_bot (h : Stage t n σ) : ¬ σ.AtBot := by
  rintro ⟨s, p', hs⟩
  have hsd : s ∈ σ.pool.dom := FMap.mem_dom_of_eq_some hs
  have one : ∀ {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}, σ.pool.dom = {t} →
      σ.pool.val t = some (c, p) → c ≠ ⊥ → False := fun hd ht hne => by
    rw [hd, Finset.mem_singleton] at hsd
    subst hsd
    exact hne (Prod.mk.inj (Option.some.inj (ht.symm.trans hs))).1
  match n, h with
  | 0, h =>
    obtain ⟨hd, c, p, ht, R, κ, rfl, -⟩ := h
    exact one hd ht (Tree.bot_ne_node _ _).symm
  | 1, h =>
    obtain ⟨hd, ℓ, c, p, ht, κ, rfl, -⟩ := h
    exact one hd ht (Tree.bot_ne_node _ _).symm
  | 2, h =>
    obtain ⟨hd, ℓ, c, p, R, ht, ⟨P, Q, κ, rfl, -⟩, -⟩ := h
    exact one hd ht (Tree.bot_ne_node _ _).symm
  | 3, h =>
    obtain ⟨a, ℓ, κc, κj, pc, pp, R, Q, -, hd, ha, ht, -, -⟩ := h
    rcases Finset.mem_insert.1 (hd hsd) with rfl | hsa
    · exact Tree.bot_ne_node _ _ (Prod.mk.inj (Option.some.inj (hs.symm.trans ht))).1
    · rw [Finset.mem_singleton] at hsa
      subst hsa
      exact Tree.bot_ne_node _ _ (Prod.mk.inj (Option.some.inj (hs.symm.trans ha))).1

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
theorem Stage.proof_step (h : Stage t n σ) (hst : Step M sem σ g s B N σ') : Stage t (n + 1) σ' := by
  have hsd := hst.mem_pool
  match n, h with
  | 0, h =>
    obtain ⟨hd, c, p, ht, R, κ, rfl, hκ⟩ := h
    rw [hd, Finset.mem_singleton] at hsd
    subst hsd
    obtain ⟨ℓ, r, p', T', -, -, -, rfl⟩ := hst.newlock_inv ht
    refine ⟨?_, ℓ, κ ℓ, p', FMap.val_insert_self _ _ _, hκ ℓ⟩
    show (σ.pool.insert s _).dom = {s}
    rw [FMap.dom_insert, hd]
    exact Finset.insert_eq_self.2 (Finset.mem_singleton_self s)
  | 1, h =>
    obtain ⟨hd, ℓ, c, p, ht, κ, rfl, hκ⟩ := h
    rw [hd, Finset.mem_singleton] at hsd
    subst hsd
    obtain ⟨r, p', T', -, -, hact, rfl⟩ := hst.acquire_inv ht
    cases hact with
    | acquire _ cl _ _ _ _ _ _ =>
      refine ⟨?_, ℓ, κ PUnit.unit, p', cl.fml, FMap.val_insert_self _ _ _, hκ,
        FMap.val_insert_self _ _ _⟩
      show (σ.pool.insert s _).dom = {s}
      rw [FMap.dom_insert, hd]
      exact Finset.insert_eq_self.2 (Finset.mem_singleton_self s)
  | 2, h =>
    obtain ⟨hd, ℓ, c, p, R, ht, ⟨P, Q, κ, rfl, ⟨κc, hc⟩, hj⟩, hl⟩ := h
    rw [hd, Finset.mem_singleton] at hsd
    subst hsd
    obtain ⟨pc, pp, pp', z, a, T', -, -, -, -, -, hap, -, hact, -, -, rfl⟩ := hst.fork_inv ht
    have has : a ≠ s := fun e => hap (by rw [hd, e]; exact Finset.mem_singleton_self s)
    obtain ⟨κj, hκj⟩ := hj a
    cases hact with
    | fork _ _ _ _ =>
      refine ⟨a, ℓ, κc, κj, pc, pp', R, Q, has, ?_, ?_, ?_, hl, FMap.val_insert_self _ _ _⟩
      · show ((σ.pool.insert a _).insert s _).dom ⊆ {s, a}
        rw [FMap.dom_insert, FMap.dom_insert, hd]
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
        tauto
      · show ((σ.pool.insert a _).insert s _).val a = _
        rw [FMap.val_insert_of_ne _ has, FMap.val_insert_self, hc]
      · show ((σ.pool.insert a _).insert s _).val s = _
        rw [FMap.val_insert_self, hκj]
  | 3, h =>
    obtain ⟨a, ℓ, κc, κj, pc, pp, R, Q, hat, hd, ha, ht, hl, hth⟩ := h
    rcases Finset.mem_insert.1 (hd hsd) with rfl | hsa
    · obtain ⟨pq, p', T', -, -, hact, -⟩ := hst.join_inv ht
      cases hact with
      | join _ _ _ _ hth' _ =>
        have e := Option.some.inj (hth'.symm.trans hth)
        cases (Prod.mk.inj e).2
    · rw [Finset.mem_singleton] at hsa
      subst hsa
      obtain ⟨r, p', T', -, -, hact, -⟩ := hst.acquire_inv ha
      cases hact with
      | acquire _ cl _ _ _ hl' _ _ =>
        have e := Option.some.inj (hl'.symm.trans hl)
        cases (Prod.mk.inj e).2

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
theorem Stage.proof_reach {x x' : Finset 𝔸 × Cfg 𝔸 S W Fml X × (Env.still X g).Q}
    (hr : (sys M sem (Env.still X g)).Reach x x') (h : ∃ n, Stage t n x.2.1) :
    ∃ n, Stage t n x'.2.1 := by
  induction hr with
  | refl => exact h
  | tail _ htr ih =>
    obtain ⟨n, hn⟩ := ih
    rcases htr with hs | ⟨acc, hm⟩
    · cases hs with
      | mk _ hst _ => exact ⟨n + 1, Stage.proof_step hn hst⟩
    · cases hm with
      | mk _ hmv _ _ _ => exact hmv.elim

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
theorem Stage.proof_not_div : ∀ (k n : ℕ), n + k = 4 →
    ∀ x : Finset 𝔸 × Cfg 𝔸 S W Fml X × (Env.still X g).Q, Stage t n x.2.1 →
      ¬ (sys M sem (Env.still X g)).Div x
  | 0, n, e, x, h, _ => by
    obtain rfl : n = 4 := e
    exact h
  | k + 1, n, e, x, h, hd => by
    rcases hd.unfold with hb | ⟨x', hs, hd'⟩
    · exact h.proof_not_bot hb
    · cases hs with
      | mk _ hst _ => exact Stage.proof_not_div k (n + 1) (by omega) _ (Stage.proof_step h hst) hd'

end Runs

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] in
theorem proof_not_nbU_of_deadlock {h : W} (hc : Deadlock 𝔸 S Fml X c) (hSp : StopOk sem Sp none) :
    ¬ NbU M sem Sp D c ((h, emp) : Part 𝔸 W Fml) := fun hn => by
  obtain ⟨t₀, -⟩ := Infinite.exists_notMem_finset (∅ : Finset 𝔸)
  have hD : D ⊆ insert t₀ (D ∪ supp h) :=
    Finset.subset_union_left.trans (Finset.subset_insert _ _)
  have ht₀ : t₀ ∈ insert t₀ (D ∪ supp h) := Finset.mem_insert_self _ _
  have hk : supp ((h, emp) : Part 𝔸 W Fml) ⊆ insert t₀ (D ∪ supp h) := by
    rw [supp_prod, supp_emp, Finset.union_empty]
    exact Finset.subset_union_right.trans (Finset.subset_insert _ _)
  have hg : supp ((emp, emp) : Part 𝔸 W Fml) ⊆ insert t₀ (D ∪ supp h) := by
    rw [supp_prod, supp_emp, supp_emp, Finset.union_empty]
    exact Finset.empty_subset _
  have hF : FitsAt sem (Cfg.one ⟨FMap.empty, FMap.empty⟩ t₀ c ((h, emp) : Part 𝔸 W Fml) none)
      ((emp, emp) : Part 𝔸 W Fml) (h, (emp : Tok 𝔸 Fml)) :=
    fitsAt_closed (t₀ := t₀) (c := c) (k := ((h, emp) : Part 𝔸 W Fml))
      (g := ((emp, emp) : Part 𝔸 W Fml)) ⟨join_emp h, join_emp _⟩
  have h0 : ∃ n, Stage t₀ n
      (Cfg.one ⟨FMap.empty, FMap.empty⟩ t₀ c ((h, emp) : Part 𝔸 W Fml) none) :=
    ⟨0, FMap.dom_single _ _, c, _, FMap.val_single_self _ _, hc⟩
  rcases hn (Env.still X ((emp, emp) : Part 𝔸 W Fml)) (insert t₀ (D ∪ supp h)) PUnit.unit t₀ _
    none hD (start_still hg ht₀ hk) hSp ⟨_, hF⟩ PUnit.unit
    ⟨_, _, Relation.ReflTransGen.refl⟩ with ⟨σ', he, D', hr⟩ | ⟨D', σ', hr, hd⟩
  · obtain ⟨n, hn'⟩ := Stage.proof_reach hr h0
    have := hn'.proof_mem
    rw [show σ'.pool.dom = ∅ from he] at this
    exact Finset.notMem_empty _ this
  · obtain ⟨n, hn'⟩ := Stage.proof_reach hr h0
    by_cases hlt : n ≤ 4
    · exact Stage.proof_not_div (4 - n) n (by omega) _ hn' hd
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
      exact hn'

end Pool

end SSA
