module

public import Silmaril.Proofs.SSA.CASContinuation.Install

public section
namespace SSA.CASContinuation.Proofs.Installed

open Nom RAV CASChoice CASWinners
variable {A X Y : Type} [DecidableEq A] [Infinite A] [Nominal A X] [Nominal A Y]
  {D B : Finset A} {K : Y → Code A X} {σ : St A (Atomic.asig A) Y} {τ : CASChoice.Pool A X}
  {v : Views A} {m n : Mem A}

theorem back_step (h : Installed K σ τ) (hk : Captures D K) (heads : Heads σ)
    {c : Cfg A X} (hs : RPoolStep (machine A) (τ, v) m B c n) (fresh : Disjoint B (supp σ)) :
    ∃ σ', RPoolStep (Atomic.mach A) (σ, v) m B (σ', c.2) n ∧ Installed K σ' c.1 := by
  cases hs
  all_goals
    obtain ⟨t, tr, eq⟩ := h.back ‹τ.tree _ = _›
    cases heads _ t tr
    all_goals
      first | erw [ins_act] at eq | erw [ins_thr] at eq
      have kind := congrArg ActSig.Act.kind (Tree.node_act_inj eq)
      cases kind
  case base.act.refl =>
    obtain ⟨rfl, rfl⟩ := Tree.node_mk_inj eq
    have act := ‹(machine A).ActStep ..›
    exact ⟨_, .base tr act fresh ‹Disjoint B (supp v)›,
      h.put hk (hasSupp_sub (St.hasSupp_tree tr) _) (St.mem_threads.mpr ⟨_, tr⟩)⟩
  case fork.fork.refl =>
    cases Tree.node_inj eq
    have ht := St.hasSupp_tree tr
    exact ⟨_, .fork tr (Finset.disjoint_singleton_left.mp fresh) ‹_› ‹_›,
      (h.put hk (hasSupp_sub ht _) (St.mem_threads.mpr ⟨_, tr⟩)).add hk (hasSupp_sub ht _) _⟩
  case join.join.refl =>
    obtain ⟨rfl, rfl⟩ := Tree.node_mk_inj eq
    exact ⟨_, .join tr ((h.ready heads).mp ‹_›),
      (h.put hk (hasSupp_sub (St.hasSupp_tree tr) _) (St.mem_threads.mpr ⟨_, tr⟩)).drop _⟩

theorem push_step (h : Installed K σ τ) (hk : Captures D K) (heads : Heads σ)
    {c : St A (Atomic.asig A) Y × Views A} (hs : RPoolStep (Atomic.mach A) (σ, v) m B c n)
    (fresh : Disjoint B (supp τ)) :
    ∃ τ', RPoolStep (machine A) (τ, v) m B (τ', c.2) n ∧ Installed K c.1 τ' := by
  cases hs
  all_goals
    have tr := ‹σ.tree _ = _›
    have hi := St.mem_threads.mpr ⟨_, tr⟩
    have ht := St.hasSupp_tree tr
    have image := h.get tr
  case base =>
    erw [ins_act] at image
    have act := ‹(Atomic.mach A).ActStep ..›
    exact ⟨_, .base image act fresh ‹Disjoint B (supp v)›,
      h.put hk (hasSupp_sub ht _) hi⟩
  case fork =>
    erw [ins_thr] at image
    exact ⟨_, .fork image (Finset.disjoint_singleton_left.mp fresh) ‹_› ‹_›,
      (h.put hk (hasSupp_sub ht _) hi).add hk (hasSupp_sub ht _) _⟩
  case join =>
    erw [ins_thr] at image
    exact ⟨_, .join image ((h.ready heads).mpr ‹_›), (h.put hk (hasSupp_sub ht _) hi).drop _⟩
  all_goals
    have hd := heads _ _ tr
    generalize eq : Tree.node _ _ = t at hd
    cases hd <;> have kind := congrArg ActSig.Act.kind (Tree.node_act_inj eq) <;> cases kind

theorem back_fault (h : Installed K σ τ) (heads : Heads σ) (f : RPoolFault (machine A) (τ, v) m) :
    RPoolFault (Atomic.mach A) (σ, v) m := by
  cases f
  all_goals
    obtain ⟨t, tr, eq⟩ := h.back ‹τ.tree _ = _›
    cases heads _ t tr
    all_goals
      first | erw [ins_act] at eq | erw [ins_thr] at eq
      have kind := congrArg ActSig.Act.kind (Tree.node_act_inj eq)
      cases kind
  case base.act.refl =>
    obtain ⟨rfl, _⟩ := Tree.node_mk_inj eq
    have act := ‹(machine A).step _ _ = none›
    exact .base tr act
  case join.join.refl =>
    obtain ⟨rfl, _⟩ := Tree.node_mk_inj eq
    have fail := ‹¬ τ.Joinable _›
    exact .join tr fun ok => fail (St.joinable_iff.mpr ((h.mode _).trans (St.joinable_iff.mp ok)))

theorem not_stuck (h : Installed K σ τ) (heads : Heads σ) (en : ∃ i, σ.Enabled i) :
    ¬ RPoolStuck9BA (machine A) (τ, v) m := by
  rintro (⟨_, off⟩ | ⟨i, k, a, κ, here, blocked⟩)
  · exact off _ (h.enabled heads en.choose_spec)
  obtain ⟨t, tr, eq⟩ := h.back here
  cases heads _ t tr
  all_goals
    first | erw [ins_act] at eq | erw [ins_thr] at eq
    have kind := congrArg ActSig.Act.kind (Tree.node_act_inj eq)
    cases kind
  exact Atomic.not_blocked ⟨_, (a, v.view i)⟩ m blocked

theorem not_bot (h : Installed K σ τ) (heads : Heads σ) : ¬ ∃ i, τ.tree i = some ⊥ := by
  rintro ⟨i, here⟩
  obtain ⟨t, tr, eq⟩ := h.back here
  cases heads _ t tr <;> first | erw [ins_act] at eq | erw [ins_thr] at eq
  all_goals exact Tree.bot_ne_node _ _ eq.symm

end SSA.CASContinuation.Proofs.Installed
