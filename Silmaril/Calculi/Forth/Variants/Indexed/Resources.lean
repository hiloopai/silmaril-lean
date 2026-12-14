module

public import Silmaril.Calculi.Forth.Variants.Indexed.Thms
public import Silmaril.Calculi.Forth.Implementations.Thms

/-! # Resource approximations with observable language faults -/

@[expose] public section

namespace Silmaril.Calculi.Forth.Variants.Indexed

variable {A P W : Type} (p : Program A P) (test : A → Bool) (h : Effects.Handler A P W)

/-- This deterministic specification includes faults and their final stores. -/
def spec : Spec (Effects.Store A W) (Effects.Reply A W) where
  accepts st := Effects.Exec ⟨p.dict, test⟩ (Effects.graph h) (.start p.main st.stack st.world)
  unique f g := by
    obtain ⟨_, hf⟩ := f; obtain ⟨_, hg⟩ := g
    exact (Effects.Runs.terminal_unique hf hg).2

/-- In the resource lattice, only fuel exhaustion counts as a refusal. -/
def approx (n : Nat) : Implementation (spec p test h) where
  run st := ((compile p).run test h n st).getLeft?
  sound {st o} ho := by
    apply (exec_iff p test h st o).mpr
    exact ⟨n, by cases e : (compile p).run test h n st <;> simp_all⟩

theorem approx_run (n : Nat) (st : Effects.Store A W) (o : Effects.Reply A W) :
    (approx p test h n).run st = some o ↔
      ∃ k, k ≤ n ∧ Effects.Runs ⟨p.dict, test⟩ (Effects.graph h) k
        (.start p.main st.stack st.world) (.inl o) := by
  rw [← terminal_iff]
  simp only [approx]
  cases (compile p).run test h n st <;> simp

theorem approx_zero : approx p test h 0 = ⊥ := rfl

theorem approx_monotone : Monotone (approx p test h) := by
  intro i j le st o ho
  obtain ⟨k, hk, hs⟩ := (approx_run p test h i st o).mp ho
  exact (approx_run p test h j st o).mpr ⟨k, hk.trans le, hs⟩

theorem approx_complete : Implementation.EventuallyComplete (approx p test h) := by
  rintro st o ⟨k, hs⟩
  exact ⟨k, fun n hn => (approx_run p test h n st o).mpr ⟨k, hn, hs⟩⟩

/-- Every finite terminal observation appears at a finite budget. -/
theorem approx_isLUB : IsLUB (Set.range (approx p test h)) ⊤ :=
  (approx_complete p test h).isLUB

end Silmaril.Calculi.Forth.Variants.Indexed
