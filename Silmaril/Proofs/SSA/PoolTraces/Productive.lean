module

public import Silmaril.Proofs.SSA.PoolTraces.Boundary

/-! Bound silent unfolding over a finite live set. Before a recursive
return can be reached, the reassembled pool must take a step.

Based on Neel Krishnaswami’s *ssa-v2*, `lean/SSA/Thread/`,
`PoolLoopCong4`, `PoolLoopCong6`. -/

@[expose] public section

namespace SSA.Pool.PoolTraces.Proofs

universe u

open SSA Nom SepAlg SSA.Pool
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y A : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 A]

variable {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}

variable {E : Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q]
  {J : Inv 𝔸 W Fml Y A} {s₀ sd : Finset 𝔸}
  {c c' : A → Tr 𝔸 Fml S (Y ⊕ A)}

/-- Before any recursive address can return, some actual pool step is needed. -/
def Ready {Q : Type u} (v : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × Q) : Prop :=
  ∀ t ∈ v.2.1.pool.dom ∪ v.2.1.out.dom, NoRight t v

omit [Nominal 𝔸 A] [Nominal 𝔸 Y] [∀ k, Nominal 𝔸 (S.Arg k)] in
theorem Ready.estep {Q : Type u} {part : Q → Part 𝔸 W Fml}
    {v v' : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × Q} (h : Ready v)
    (hs : EStep M sem part v v') (hd : rmeas v' < rmeas v) : Ready v' := by
  intro t ht
  refine (h t ?_).estep hs hd
  cases hs with
  | @mk D σ τ q s B N z hf hst hdis =>
    change t ∈ σ.pool.dom ∪ σ.out.dom
    change t ∈ τ.pool.dom ∪ τ.out.dom at ht
    change 2 * τ.pool.dom.card + τ.out.dom.card < 2 * σ.pool.dom.card + σ.out.dom.card at hd
    have hts : t = s → t ∈ σ.pool.dom := fun e => e ▸ hst.mem_pool
    cases hst <;> simp only [Cfg.setThr, Cfg.withTbl, Cfg.dropThr, Cfg.putOut, Cfg.setRest,
      Cfg.setTok, Cfg.dropTok, FMap.dom_insert, FMap.dom_erase, Finset.mem_union,
      Finset.mem_insert, Finset.mem_erase] at ht ⊢ <;> try tauto
    case fork =>
      simp only [Cfg.setThr, Cfg.withTbl, Cfg.setTok, FMap.dom_insert] at hd
      have hc : ∀ a : 𝔸, σ.pool.dom.card ≤ (insert s (insert a σ.pool.dom)).card :=
        fun a => Finset.card_le_card ((Finset.subset_insert a _).trans (Finset.subset_insert s _))
      grind

omit [Nominal 𝔸 A] [Nominal 𝔸 Y] [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] in
theorem Ready.emove {Q : Type u} {part : Q → Part 𝔸 W Fml}
    {mv : Q → Finset 𝔸 → Finset 𝔸 → MvLbl 𝔸 W Fml (Y ⊕ A) → Q → Prop}
    {v v' : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × Q} (h : Ready v)
    (hm : EMove sem part mv v v') : Ready v' := by
  intro t ht
  refine (h t ?_).emove hm
  cases hm with
  | mk _ _ hs _ _ => exact Finset.union_subset_union (le_of_eq (congrArg FMap.dom hs.ids.1)) hs.ids.2 ht

omit [DecidableEq 𝔸] [Infinite 𝔸] [Nominal 𝔸 Fml] [∀ k, Nominal 𝔸 (S.Arg k)]
  [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 A] in
private theorem productive {v : Tr 𝔸 Fml S (Y ⊕ A)} (hn : Tree.bind v (Tree.go c') ≠ ⊥) :
    ∃ ℓ : ℕ, ∀ m, ℓ ≤ m → ∀ a, unroll c' m v ≠ Tree.ret (.inr a) := by
  rcases Tree.cases v with rfl | ⟨y | a, rfl⟩ | ⟨α, κ, rfl⟩
  · exact (hn (Tree.bot_bind _)).elim
  · exact ⟨0, fun m _ a he => by
      rw [unroll, Tree.ret_bind] at he
      cases Tree.ret_inj he⟩
  · rw [Tree.go_inr] at hn
    obtain ⟨ℓ, hℓ⟩ := Tree.rounds_ne_ret_inr hn
    exact ⟨ℓ, fun m hm z he => by rw [unroll, Tree.ret_bind] at he; exact hℓ m hm z he⟩
  · exact ⟨0, fun m _ a he => by
      rw [unroll, Tree.bind_node] at he
      exact Tree.ret_ne_node _ _ _ he.symm⟩

variable {u' : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q} {D : Finset 𝔸} {σ₁ : OpenCfg 𝔸 S W Fml Y A}
  {x : Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q} {σc ρ' : Cfg 𝔸 S W Fml Y} {qc : E.Q}

theorem Boundary.ready (hB : Boundary M sem E J sd c c' u' D σ₁ x σc qc ρ')
    (hb : ¬ (sys M sem E).bot u') :
    ∃ ℓ : ℕ, ∀ m, ℓ ≤ m → Ready (D, mapLive (unroll c' m) σ₁, x) := by
  have hi : ∀ t ∈ σ₁.pool.dom, ∃ ℓ : ℕ, ∀ m, ℓ ≤ m →
      NoRight t (D, mapLive (unroll c' m) σ₁, x) := by
    intro t ht
    obtain ⟨⟨v, p⟩, hv⟩ := FMap.mem_dom_iff.1 ht
    have hne : Tree.bind v (Tree.go c') ≠ ⊥ := by
      intro he
      obtain ⟨w, hw, he'⟩ := hB.right.thr hv
      change w = Tree.bind v (Tree.go c') at he'
      rw [he', he] at hw
      have hj := hB.join
      cases hj with
      | mk hsp _ _ _ _ => exact hb ⟨t, p, hsp.pool.left hw⟩
    obtain ⟨ℓ, hℓ⟩ := productive hne
    refine ⟨ℓ, fun m hm => ⟨hB.left.ids (Finset.mem_union_left _ ht), ?_, ?_⟩⟩
    · intro a r he
      exact hℓ m hm a (Prod.mk.inj (Option.some.inj ((mapped _ hv).symm.trans he))).1
    · intro a r he
      have hh : t ∈ σ₁.out.dom := FMap.mem_dom_of_eq_some he
      rw [hB.right.out_empty] at hh
      exact Finset.notMem_empty _ hh
  have hall : ∀ U : Finset 𝔸, U ⊆ σ₁.pool.dom → ∃ ℓ : ℕ, ∀ m, ℓ ≤ m →
      ∀ t ∈ U, NoRight t (D, mapLive (unroll c' m) σ₁, x) := by
    intro U
    induction U using Finset.induction with
    | empty => exact fun _ => ⟨0, fun _ _ _ ht => (Finset.notMem_empty _ ht).elim⟩
    | @insert t U _ ih =>
      intro he
      obtain ⟨n, hn⟩ := hi t (he (Finset.mem_insert_self _ _))
      obtain ⟨k, hk⟩ := ih ((Finset.subset_insert t _).trans he)
      refine ⟨max n k, fun m hm a ha => ?_⟩
      rcases Finset.mem_insert.1 ha with rfl | ha
      · exact hn m ((le_max_left _ _).trans hm)
      · exact hk m ((le_max_right _ _).trans hm) a ha
  obtain ⟨ℓ, hℓ⟩ := hall σ₁.pool.dom subset_rfl
  refine ⟨ℓ, fun m hm t ht => hℓ m hm t ?_⟩
  change t ∈ σ₁.pool.dom ∪ σ₁.out.dom at ht
  simpa only [hB.right.out_empty, Finset.union_empty] using ht

end SSA.Pool.PoolTraces.Proofs
