module

public import Silmaril.SSA.CASCounterTermination.Comparison.Defs
public import Silmaril.Proofs.SSA.CASCounterTermination.Tail

/-! The same program on machines without views. A failed CAS preserves
memory. Its reply need not equal the current value to prove exactness on exit. -/

@[expose] public section
namespace SSA.CASCounterTermination.Proofs

open Nom RAV
variable {A W : Type} [DecidableEq A] [Infinite A] [NomSepAlg A W]
    {M : Machine A (Atomic.asig A) W} {p : Code A} {σ τ : St A (Atomic.asig A) (Val A)}
    {w u z : W} {B : Finset A} {l : A} {x : Val A}

private theorem node_inv {op : (Atomic.asig A).Kind} {a : (Atomic.asig A).Arg op}
    {κ : (Atomic.asig A).Ret op → Code A} (hs : HasSupp p) (hp : p = Tree.node ⟨.inl op, a⟩ κ)
    (s : M.PoolStep (St.init p) w B τ u) :
    ∃ b, M.ActStep ⟨op, a⟩ w B b u ∧ τ = St.init (κ b) := by
  cases s
  all_goals
    obtain ⟨rfl, eq⟩ := actor hs ‹(St.init p).tree _ = _›
    have kinds := congrArg ActSig.Act.kind (Tree.node_act_inj (eq.trans hp))
    cases kinds
  obtain ⟨rfl, rfl⟩ := Tree.node_mk_inj (eq.trans hp)
  exact ⟨_, by assumption, rfl⟩

private theorem ret_inv (hs : HasSupp p) (hp : p = Tree.ret x)
    (s : M.PoolStep (St.init p) w B τ u) : False := by
  cases s
  all_goals
    obtain ⟨_, eq⟩ := actor hs ‹(St.init p).tree _ = _›
    exact Tree.ret_ne_node _ _ _ (eq.trans hp).symm

theorem first_supp (l : A) : HasSupp (first l (.num 0)) := by
  have hs := supported (A := A)
  rw [start_eq] at hs
  exact hasSupp_sub hs l

theorem loop_supp (l : A) (v : Val A) : HasSupp (loop l v) := by
  have hs := first_supp l
  rw [first_eq] at hs
  have h₀ : HasSupp (loop l (.num 0)) := hasSupp_sub hs (.inr .unit)
  rw [loop_eq] at h₀
  exact hasSupp_sub h₀ (.inl v)

theorem new_step (s : M.ActStep ⟨.inr .allocAt, Val.num 0⟩ w {l} l u) :
    M.PoolStep (St.init (program A)) w {l} (St.init (first l (.num 0))) u :=
  .base ((St.tree_init_main supported).trans (congrArg some start_eq)) s (by rw [pool_support]; simp)

theorem compare_step {f : Val A ⊕ PUnit.{1} → Code A} {b : Val A ⊕ PUnit.{1}}
    (hs : HasSupp p) (hp : p = Tree.node ⟨.inl (.inr .cas), (l, x, Atomic.vsucc x)⟩ f)
    (s : M.ActStep ⟨.inr .cas, (l, x, Atomic.vsucc x)⟩ w ∅ b u) :
    M.PoolStep (St.init p) w ∅ (St.init (f b)) u :=
  .base ((St.tree_init_main hs).trans (congrArg some hp)) s (by simp)

-- `store l i` is the entire memory after i successful updates.
structure Moves (M : Machine A (Atomic.asig A) W) (w : W) (store : A → ℕ → W) : Prop where
  alloc : ∀ {B} {l : A} {u}, M.ActStep ⟨.inr .allocAt, Val.num 0⟩ w B l u ↔
    B = {l} ∧ l ∉ supp w ∧ u = store l 0
  cas : ∀ {l i x B} {b : Val A ⊕ PUnit.{1}} {u}, M.ActStep ⟨.inr .cas, (l, x, Atomic.vsucc x)⟩ (store l i) B b u →
    B = ∅ ∧ ((∃ y, b = .inl y ∧ u = store l i) ∨
      (b = .inr .unit ∧ x = .num i ∧ u = store l (i + 1)))
  hit : ∀ l i, M.ActStep ⟨.inr .cas, (l, .num i, .num (i + 1))⟩
    (store l i) ∅ (.inr .unit) (store l (i + 1))
  miss : ∀ l, M.ActStep ⟨.inr .cas, (l, .num 0, .num 1)⟩ (store l 1) ∅ (.inl (.num 1)) (store l 1)

variable {store : A → ℕ → W}

private inductive Phase (l : A) (s : ℕ → W) : St A (Atomic.asig A) (Val A) → W → Prop
  | first (v : Val A) (h : HasSupp (first l v)) : Phase l s (St.init (first l v)) (s 0)
  | second (v : Val A) : Phase l s (St.init (loop l v)) (s 1)
  | done : Phase l s (St.init (Tree.ret (.num 1))) (s 2)

omit [Infinite A] in
private theorem result_supp : HasSupp (Tree.ret (.num 1) : Code A) :=
  ⟨∅, fun π _ => Tree.smul_ret π _⟩

omit [Infinite A] in
private theorem result_done : (St.init (Tree.ret (.num 1) : Code A)).Done (.num 1) :=
  St.done_iff.2 ⟨St.tree_init_main result_supp, fun _ _ h => .inl ⟨_, (actor result_supp h).2⟩⟩

private theorem Moves.finish (h : Moves M w store) (run : M.PoolExits σ u B x z)
    (pos : Phase l (store l) σ u) : B = ∅ ∧ x = .num 1 ∧ z = store l 2 := by
  induction run with
  | done done =>
    cases pos with
    | first v hs => exact (St.not_done_of_enabled (enabled hs (first_eq l v)) ⟨_, done⟩).elim
    | second v => exact (St.not_done_of_enabled (enabled (loop_supp l v) (loop_eq l v)) ⟨_, done⟩).elim
    | done => exact ⟨rfl, done.unique result_done, rfl⟩
  | step s _ ih =>
    cases pos with
    | first v hs =>
      obtain ⟨_, act, rfl⟩ := node_inv hs (first_eq l v) s
      obtain ⟨rfl, ⟨y, rfl, rfl⟩ | ⟨rfl, _, rfl⟩⟩ := h.cas act
      · rw [first_eq] at hs
        simpa only [Finset.empty_union] using ih (.first y (hasSupp_sub hs (.inl y)))
      · simpa only [Finset.empty_union] using ih (.second (.num 0))
    | second v =>
      obtain ⟨_, act, rfl⟩ := node_inv (loop_supp l v) (loop_eq l v) s
      obtain ⟨rfl, ⟨y, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩⟩ := h.cas act
      · simpa only [Finset.empty_union] using ih (.second y)
      · simpa only [Finset.empty_union] using ih .done
    | done => exact (ret_inv result_supp rfl s).elim

theorem Moves.exits (h : Moves M w store) :
    M.PoolExits (St.init (program A)) w B x z ↔
      x = .num 1 ∧ ∃ l, B = {l} ∧ l ∉ supp w ∧ z = store l 2 := by
  constructor
  · intro run
    cases run with
    | done hx => exact (St.not_done_of_enabled (enabled supported start_eq) ⟨_, hx⟩).elim
    | step s rest =>
      obtain ⟨l, act, rfl⟩ := node_inv supported start_eq s
      change A at l
      obtain ⟨rfl, hl, rfl⟩ := h.alloc.1 act
      obtain ⟨rfl, hx, hz⟩ := h.finish rest (.first _ (first_supp l))
      exact ⟨hx, l, Finset.union_empty _, hl, hz⟩
  · rintro ⟨rfl, l, rfl, hl, rfl⟩
    have a := new_step (h.alloc.2 ⟨rfl, hl, rfl⟩)
    have b := compare_step (first_supp l) (first_eq l (.num 0)) (h.hit l 0)
    have c := compare_step (loop_supp l _) (loop_eq l (.num 0)) (h.miss l)
    have d := compare_step (loop_supp l _) (loop_eq l (.num 1)) (h.hit l 1)
    have run := Machine.PoolExits.step a (.step b (.step c (.step d (.done result_done))))
    simpa only [Finset.union_empty] using run

end SSA.CASCounterTermination.Proofs
