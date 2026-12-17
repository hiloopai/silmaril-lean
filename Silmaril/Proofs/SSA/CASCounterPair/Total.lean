module

public import Silmaril.Proofs.SSA.CASCounterPair.Progress
import Silmaril.SSA.MixedSCBounds.Pool.Thms

/-! A decreasing step count excludes divergence even for adversarial
scheduling. Strong SC bad runs would lift to bad RA runs. -/

public section
namespace SSA.CASCounterPair.Proofs

open Nom RAV Silmaril.SSA.MixedSCBounds
variable {A : Type} [DecidableEq A] [Infinite A] {c : Pool A × Views A} {m : Mem A}

private def Settles (c : Pool A × Views A) (m : Mem A) : Prop :=
  ¬ RPoolDeadlocks9BA (Atomic.mach A) c m ∧ ¬ RPoolDiverges (Atomic.mach A) c m

private theorem settles (nb : ¬ ∃ i, c.1.tree i = some ⊥)
    (ok : (∃ x, c.1.Done x) ∨ ∃ i, c.1.Enabled i)
    (cont : ∀ {B d n}, RPoolStep (Atomic.mach A) c m B d n → Settles d n) : Settles c m := by
  constructor
  · rintro ⟨_, _, reach, stuck⟩
    cases reach with
    | refl =>
      rcases stuck with ⟨nd, ne⟩ | ⟨_, _, _, _, _, empty⟩
      · exact ok.elim nd (fun ⟨i, h⟩ => ne i h)
      · exact Atomic.not_blocked _ _ empty
    | step s r => exact (cont s).1 ⟨_, _, r, stuck⟩
  · rintro ⟨D, here, next⟩
    obtain bot | ⟨_, _, _, s, more⟩ := next _ _ here
    · exact nb bot
    · exact (cont s).2 ⟨D, more, next⟩

private theorem race_settles (l a : A) (m : Mem A) (V : RA.View A) (t : ℕ) (ht : 0 < t) (p : Phase) :
    Settles (p.pool l a, p.views V l a t) (p.mem m V l t ht) := by
  generalize e : remaining p = k
  induction k using Nat.strong_induction_on generalizing p with
  | ind k ih =>
    refine settles (not_bot l a p) ?_ ?_
    · obtain ⟨f, rfl⟩ | ⟨_, move⟩ := advance p
      · exact .inl ⟨_, done l a f⟩
      · exact .inr (enabled l a move)
    · intro B d n s
      obtain ⟨_, q, move, rfl, rfl⟩ := (ra_step l a m V t ht).1 s
      have cost := tick move
      exact ih (remaining q) (by omega) q rfl

theorem ra_total (m : Mem A) (V : RA.View A) :
    ¬ RPoolFaults (Atomic.mach A) (St.init (program A), Views.init V) m ∧
    ¬ RPoolDeadlocks9BA (Atomic.mach A) (St.init (program A), Views.init V) m ∧
    ¬ RPoolDiverges (Atomic.mach A) (St.init (program A), Views.init V) m := by
  refine ⟨Atomic.CASUse.closed_not_faults triple m V, settles ?_ (.inr ⟨_, start_enabled⟩) ?_⟩
  · rintro ⟨_, bot⟩
    exact Tree.bot_ne_node _ _ ((singleton supported bot).2.trans start)
  intro B d n s
  obtain ⟨l, t, ht, _, hl, rfl, rfl⟩ := (ra_alloc m V).1 s
  refine settles ?_ (.inr ⟨_, fork_enabled l⟩) ?_
  · rintro ⟨_, bot⟩
    exact Tree.bot_ne_node _ _ ((singleton (fork_supp l) bot).2.trans (fork l))
  intro C d n s
  obtain ⟨a, _, _, rfl, rfl⟩ := (ra_fork l m V t ht hl).1 s
  exact race_settles l a m V t ht .race

theorem sc_total (h : Heap A) :
    ¬ (strong A).PoolFaults (St.init (program A)) h ∧
    ¬ (strong A).PoolDeadlocks (St.init (program A)) h ∧
    ¬ (strong A).PoolDiverges (St.init (program A)) h := by
  obtain ⟨safe, live, term⟩ := ra_total (ofHeap h) RA.View.zero
  rw [← erase_ofHeap h]
  exact ⟨strong_below.not_faults strong_equivariant safe,
    fun d => live (strong_below.deadlocks strong_equivariant strong_not_blocked safe d),
    fun d => term (strong_below.diverges strong_equivariant safe d)⟩

end SSA.CASCounterPair.Proofs
