module

public import Silmaril.SSA.Refinement.LocalOutcomes.Defs
import Silmaril.Proofs.SSA.Refinement.LocalOutcomes.Table
import Silmaril.Proofs.SSA.Refinement.LocalOutcomes.Fault
import Silmaril.Proofs.SSA.Refinement.LocalOutcomes.Base
import Silmaril.SSA.Krishnaswami.Thread.PoolBridge.Thms
import Silmaril.SSA.Krishnaswami.Thread.PoolCarry.Thms

/-! New proofs for **Neel Krishnaswami**, *ssa-v2*, refinement §§4.1 and 4.11.
Inspect the whole pool transition, including both ways of stopping a child. -/

public section

universe u

namespace SSA.Pool.LocalOutcomes.Proofs

open Nom SepAlg Machine
open scoped Pointwise ProdAlg

variable {𝔸 W Fml X : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}}
  [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [∀ k, Nominal 𝔸 (S.Ret k)]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)} {D : Finset 𝔸}
  {σ : Cfg 𝔸 S W Fml X} {t : 𝔸} {p g z : Part 𝔸 W Fml}
  {c : Tree (thrSigF 𝔸 Fml S).R X}

omit [Nominal 𝔸 Fml] in
theorem waits_node {a : (thrSigF 𝔸 Fml S).Act}
    {κ : (thrSigF 𝔸 Fml S).R a → Tree (thrSigF 𝔸 Fml S).R X} {w : W} :
    Waits M σ w (Tree.node a κ) ↔ NodeWaits M σ w a := by
  refine ⟨?_, fun h => ⟨a, κ, rfl, h⟩⟩
  rintro ⟨_, _, eq, h⟩
  rwa [Tree.node_act_inj eq]

theorem step_not_waits {B N : Finset 𝔸} {σ' : Cfg 𝔸 S W Fml X}
    (hf : FitsAt sem σ g z) (ht : σ.pool.val t = some (c, p)) (st : Step M sem σ g t B N σ') :
    ¬ Waits M σ z.1 c := by
  intro hw
  have atHead : ∀ {c' p'}, σ.pool.val t = some (c', p') → Waits M σ z.1 c' :=
    fun hv => (Prod.mk.inj (Option.some.inj (ht.symm.trans hv))).1 ▸ hw
  cases st with
  | ret hv =>
    obtain ⟨_, _, eq, _⟩ := atHead hv
    exact Tree.ret_ne_node _ _ _ eq
  | base hv he j act _ =>
    obtain rfl := join_func j (hf.thr_join hv he)
    obtain ⟨O, eq, mem, _⟩ := act
    have empty := waits_node.mp (atHead hv)
    obtain rfl := Option.some.inj (eq.symm.trans empty)
    exact mem
  | join hv act =>
    obtain ⟨_, seen⟩ := waits_node.mp (atHead hv)
    obtain ⟨_, _, _, stopped, _⟩ := act.join_inv
    cases Option.some.inj (seen.symm.trans stopped)
  | acquire hv act =>
    obtain ⟨_, seen⟩ := waits_node.mp (atHead hv)
    obtain ⟨_, _, _, _, _, free, _⟩ := act.acquire_inv
    cases Option.some.inj (seen.symm.trans free)
  | fork hv _ _ _ _ _ _ _ _ | newlock hv _ | detach hv _ | release hv _ | destroy hv _ =>
    exact waits_node.mp (atHead hv)
  | stop hv _ _ _ | stopRest hv _ _ _ _ =>
    exact waits_node.mp (atHead hv)

theorem canStep_iff (hf : FitsAt sem σ g z) (ht : σ.pool.val t = some (c, p))
    (nf : ¬ ThreadFault M sem D (σ.tok.val t) c p) (E : Finset 𝔸) :
    CanStep M sem E σ g t ↔ c ≠ ⊥ ∧ ¬ Waits M σ z.1 c := by
  constructor
  · rintro ⟨_, _, _, st, _⟩
    exact ⟨fun eq => st.not_bot (eq ▸ ht), step_not_waits hf ht st⟩
  rintro ⟨nb, nw⟩
  rcases Tree.cases c with rfl | ⟨x, rfl⟩ | ⟨⟨k, v⟩, κ, rfl⟩
  · exact (nb rfl).elim
  · exact ⟨_, _, _, Step.ret ht, Finset.disjoint_empty_left _⟩
  rw [waits_node] at nw
  rw [threadFault_node, not_not] at nf
  cases k with
  | inr k => exact table_step hf ht nf E nw
  | inl k =>
    obtain ⟨O, eq, all⟩ := base_outcomes hf ht nf E
    have ne : O ≠ ∅ := fun e => nw (eq.trans (congrArg some e))
    obtain ⟨o, ho⟩ := Set.nonempty_iff_ne_empty.mpr ne
    obtain ⟨_, _, _, _, dis, _, _, st, _⟩ := (all o).mp ho
    exact ⟨_, _, _, st, dis.mono_right Finset.subset_union_right⟩

theorem trichotomy (hf : FitsAt sem σ g z) (ht : σ.pool.val t = some (c, p)) (nb : c ≠ ⊥) :
    ThreadFault M sem D (σ.tok.val t) c p ∨
      ¬ ThreadFault M sem D (σ.tok.val t) c p ∧
        ((Waits M σ z.1 c ∧ ¬ CanStep M sem ∅ σ g t) ∨
          (¬ Waits M σ z.1 c ∧ ∀ E, CanStep M sem (D ∪ E) σ g t)) := by
  by_cases bad : ThreadFault M sem D (σ.tok.val t) c p
  · exact .inl bad
  refine .inr ⟨bad, ?_⟩
  by_cases wait : Waits M σ z.1 c
  · exact .inl ⟨wait, fun h => ((canStep_iff hf ht bad _).mp h).2 wait⟩
  · exact .inr ⟨wait, fun E => (canStep_iff hf ht bad _).mpr ⟨nb, wait⟩⟩

theorem all_wait_iff (hf : FitsAt sem σ g z) (nf : ¬ LocalFault M sem D σ)
    (nb : ∀ t p, σ.pool.val t ≠ some (⊥, p)) (E : Finset 𝔸) :
    (∀ t c p, σ.pool.val t = some (c, p) → Waits M σ z.1 c) ↔
      ¬ ∃ t, CanStep M sem E σ g t := by
  constructor
  · rintro all ⟨t, _, _, _, st, _⟩
    obtain ⟨⟨c, p⟩, ht⟩ := FMap.mem_dom_iff.mp st.mem_pool
    exact step_not_waits hf ht st (all t c p ht)
  intro hn t c p ht
  by_contra nw
  have safe := fun bad => nf ⟨t, c, p, ht, bad⟩
  exact hn ⟨t, (canStep_iff hf ht safe E).mpr ⟨fun e => nb t p (e ▸ ht), nw⟩⟩

theorem no_eStep_iff {Q : Type u} {part : Q → Part 𝔸 W Fml} {q : Q}
    (hf : FitsAt sem σ (part q) z) (nf : ¬ LocalFault M sem D σ)
    (nb : ∀ t p, σ.pool.val t ≠ some (⊥, p)) :
    (¬ ∃ v, EStep M sem part (D, σ, q) v) ↔
      ∀ t c p, σ.pool.val t = some (c, p) → Waits M σ z.1 c := by
  rw [all_wait_iff hf nf nb (D ∪ supp z.1)]
  constructor
  · rintro hn ⟨_, _, _, _, st, fresh⟩
    exact hn ⟨_, .mk hf st fresh⟩
  · rintro hn ⟨_, step⟩
    cases step with
    | mk hz st fresh =>
      obtain rfl := hf.prod.func hz.prod
      exact hn ⟨_, _, _, _, st, fresh⟩

omit [Nominal 𝔸 Fml] in
theorem waits_iff_of_progress (hI0 : ∀ a w, M.step a w ≠ some ∅) (w : W) :
    Waits M σ w c ↔
      (∃ ℓ : 𝔸, ∃ κ R, c = Tree.node ⟨.inr .acquire, ℓ⟩ κ ∧ σ.lk.val ℓ = some (R, .held)) ∨
      (∃ i : 𝔸, ∃ κ Q, c = Tree.node ⟨.inr .join, i⟩ κ ∧ σ.th.val i = some (Q, .running)) := by
  constructor
  · rintro ⟨⟨k | k, v⟩, κ, rfl, h⟩
    · exact (hI0 _ w h).elim
    cases k <;> try exact False.elim h
    · obtain ⟨Q, h⟩ := h
      exact .inr ⟨v, κ, Q, rfl, h⟩
    · obtain ⟨R, h⟩ := h
      exact .inl ⟨v, κ, R, rfl, h⟩
  · rintro (⟨_, _, _, rfl, h⟩ | ⟨_, _, _, rfl, h⟩) <;> exact ⟨_, _, rfl, _, h⟩

theorem at_bottom (ht : σ.pool.val t = some (⊥, p)) (w : W) :
    ¬ ThreadFault M sem D (σ.tok.val t) (⊥ : Tree (thrSigF 𝔸 Fml S).R X) p ∧
      ¬ Waits M σ w ⊥ ∧ ¬ CanStep M sem ∅ σ g t :=
  ⟨fun ⟨a, κ, eq, _⟩ => Tree.bot_ne_node a κ eq,
    fun ⟨a, κ, eq, _⟩ => Tree.bot_ne_node a κ eq,
    fun ⟨_, _, _, st, _⟩ => st.not_bot ht⟩

theorem disabled_iff {E : Pool.Env 𝔸 W Fml X} {q : E.Q}
    (hf : FitsAt sem σ (E.part q) z) (nf : ¬ LocalFault M sem D σ) (nb : ¬ σ.AtBot) :
    (∀ v, ¬ (sys M sem E).tr (D, σ, q) v) ↔
      (∀ t c p, σ.pool.val t = some (c, p) → Waits M σ z.1 c) ∧
        (∀ b v, ¬ (sys M sem E).move (D, σ, q) b v) := by
  rw [← no_eStep_iff hf nf (fun t p ht => nb ⟨t, p, ht⟩)]
  constructor
  · exact fun hn => ⟨fun ⟨v, st⟩ => hn v (.inl st), fun b v mv => hn v (.inr ⟨b, mv⟩)⟩
  · rintro ⟨hn, hm⟩ v (st | ⟨b, mv⟩)
    · exact hn ⟨v, st⟩
    · exact hm b v mv

end SSA.Pool.LocalOutcomes.Proofs
