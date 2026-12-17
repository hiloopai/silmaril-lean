module

public import Silmaril.Proofs.SSA.CASCounterPair.Steps
public import Silmaril.Proofs.SSA.CASCounterPair.Fork

/-! Accounting for blocked joins, terminated children and bottom. -/

@[expose] public section
namespace SSA.CASCounterPair.Proofs

open Nom RAV
variable {A : Type} [DecidableEq A] [Infinite A] (l a : A) {p q : Phase} {x : Val A}

omit [Infinite A] in
theorem start_enabled : (St.init (program A)).Enabled Thr.main :=
  ⟨_, (St.tree_init_main supported).trans (congrArg some start),
    (St.init (program A)).enabledT_node Sum.inl_ne_inr Sum.inl_ne_inr Sum.inl_ne_inr⟩

theorem fork_enabled : (St.init (Tree.forget (contend l))).Enabled Thr.main :=
  ⟨_, (St.tree_init_main (fork_supp l)).trans (congrArg some (fork l)),
    (St.init (Tree.forget (contend l))).enabledT_node (by intro e; cases e)
      (by intro e; cases e) (by intro e; cases e)⟩

omit [Infinite A] in
theorem done (f : Side) : ((Phase.joined f).pool l a).Done (.num f.result) :=
  St.done_iff.2 ⟨St.tree_init_main (result_supp _),
    fun _ _ h => .inl ⟨_, (singleton (result_supp _) h).2⟩⟩

theorem enabled (e : Next p q) : ∃ i, (p.pool l a).Enabled i := by
  obtain ⟨i, k, h⟩ | ⟨f, rfl, rfl⟩ := next_cases e
  · exact ⟨_, _, spinning (turn_slot h), (p.pool l a).enabledT_node
      Sum.inl_ne_inr Sum.inl_ne_inr Sum.inl_ne_inr⟩
  · exact ⟨_, _, parent_both f, St.enabledT_join_iff.2 (ready f).not_joinWait⟩

theorem not_bot (p : Phase) : ¬ ∃ i, (p.pool l a).tree i = some ⊥ := by
  rintro ⟨_, here⟩
  rcases focus here with ⟨i, k, _, _, eq⟩ | ⟨_, _, eq, _⟩ | eq | ⟨_, eq⟩
  · exact Tree.bot_ne_node _ _ (eq.trans (round ..))
  · exact Tree.bot_ne_node _ _ eq
  · exact Tree.bot_ne_node _ _ eq
  · exact Tree.bot_ne_ret _ eq

def remaining : Phase → ℕ
  | .race => 4
  | .won _ => 3
  | .retry _ => 2
  | .both _ => 1
  | .joined _ => 0

theorem tick (e : Next p q) : remaining p = remaining q + 1 := by cases e <;> rfl

theorem advance (p : Phase) : (∃ f, p = .joined f) ∨ ∃ q, Next p q := by
  cases p with
  | race => exact .inr ⟨_, .win .parent⟩
  | won f => exact .inr ⟨_, .miss f⟩
  | retry f => exact .inr ⟨_, .hit f⟩
  | both f => exact .inr ⟨_, .join f⟩
  | joined f => exact .inl ⟨f, rfl⟩

theorem done_only (d : (p.pool l a).Done x) : ∃ f, p = .joined f ∧ x = .num f.result := by
  obtain ⟨f, rfl⟩ | ⟨_, e⟩ := advance p
  · exact ⟨f, rfl, d.unique (done l a f)⟩
  · obtain ⟨_, live⟩ := enabled l a e
    exact (St.not_done_of_enabled live ⟨x, d⟩).elim

end SSA.CASCounterPair.Proofs
