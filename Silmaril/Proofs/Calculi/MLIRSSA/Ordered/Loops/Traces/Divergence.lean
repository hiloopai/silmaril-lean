module

public import Silmaril.Calculi.MLIRSSA.Ordered.Loops.Traces.System
import Silmaril.Proofs.Calculi.MLIRSSA.Ordered.Loops.Traces.Outcomes

public section

namespace Silmaril.MLIRSSA.Ordered.Loops.Traces.Proofs

open Silmaril.SSA.RVSDG (Dialect)
open _root_.SSA (Tree Sys)

variable {V : Type} {D : Dialect.{0,0} V PUnit} {M : Model D} {b : Row V}

/-- A raw infinite path cannot stop at the first boundary. -/
private theorem pass_first {q : Config M b} {h : Head M b} (first : First q h)
    (inf : InfiniteTrace Moves q) :
    ∃ e r, (machineLTS M b).Tr q e r ∧ InfiniteTrace Moves r := by
  induction first with
  | @done q hd eq =>
    obtain ⟨u, step, tail⟩ := inf.unfold
    rw [Moves, ← Set.mem_singleton_iff.mp eq] at step
    cases hd with
    | done => exact step.elim
    | ask a k =>
      obtain ⟨r, ok, e⟩ := step
      exact ⟨⟨a, r⟩, u, ⟨k, .done eq, ok, e⟩, tail⟩
  | step eq _ ih =>
    obtain ⟨u, step, tail⟩ := inf.unfold
    rw [Moves, ← Set.mem_singleton_iff.mp eq] at step
    cases step
    obtain ⟨e, r, ⟨k, first, ok, dest⟩, inf⟩ := ih tail
    exact ⟨e, r, ⟨k, .step eq first, ok, dest⟩, inf⟩

theorem div_iff (q : Config M b) : (system M b).Div (denote q) ↔ InfiniteTrace Moves q := by
  constructor
  · refine InfiniteTrace.coinduct (fun u => (system M b).Div (denote u)) ?_
    intro u h
    rw [advance_eq] at h
    cases e : advance u with
    | inr v =>
      rw [e] at h
      exact ⟨v, by rw [Moves, e], h⟩
    | inl hd =>
      rw [e] at h
      cases hd with
      | done y =>
        rcases h.unfold with bot | ⟨v, ⟨_, k, eq, _⟩, _⟩
        · exact (Tree.bot_ne_ret y bot.symm).elim
        · exact (Tree.ret_ne_node y _ k eq).elim
      | ask a k =>
        rcases h.unfold with bot | ⟨v, ⟨_, step⟩, tail⟩
        · exact (Tree.bot_ne_node a _ bot.symm).elim
        obtain ⟨r, ok, _, rfl⟩ := step_node M step
        exact ⟨k r, by rw [Moves, e]; exact ⟨r, ok, rfl⟩, tail⟩
  · intro inf
    refine ⟨fun t => ∃ u, denote u = t ∧ InfiniteTrace Moves u, ⟨q, rfl, inf⟩, ?_⟩
    rintro _ ⟨u, rfl, h⟩
    by_cases hs : Silent u
    · exact .inl ((silent_iff u).2 hs)
    obtain ⟨_, first⟩ := Classical.byContradiction (fun hn => hs ((silent_iff_no_first u).2 hn))
    obtain ⟨e, r, step, tail⟩ := pass_first first h
    obtain ⟨t, tr, eq⟩ := (bisimulation M b).follow_fst rfl step
    exact .inr ⟨t, ⟨e, tr⟩, r, eq, tail⟩

theorem div_cases (t : Behavior M b) :
    (system M b).Div t ↔ (∃ es, treeObserves t (.after es .silent)) ∨
      ∃ es, treeObserves t (.forever es) := by
  constructor
  · intro h
    by_cases hs : ∃ es, treeObserves t (.after es .silent)
    · exact .inl hs
    have live : InfiniteTrace (system M b).step t := by
      refine InfiniteTrace.coinduct
        (fun u => (system M b).Div u ∧ ¬ ∃ es, treeObserves u (.after es .silent)) ?_ ⟨h, hs⟩
      rintro u ⟨d, ne⟩
      rcases d.unfold with bot | ⟨v, ⟨e, step⟩, tail⟩
      · exact (ne ⟨[], u, .refl, bot⟩).elim
      refine ⟨v, ⟨e, step⟩, tail, ?_⟩
      rintro ⟨es, w, path, bot⟩
      exact ne ⟨_, w, .stepL step path, bot⟩
    obtain ⟨xs, first, path⟩ := live
    exact .inr ⟨fun n => (path n).choose, xs, first, fun n => (path n).choose_spec⟩
  · rintro (⟨_, _, path, bot⟩ | ⟨es, xs, rfl, path⟩)
    · induction path with
      | refl => exact Sys.Div.of_bot bot
      | stepL step _ ih => exact Sys.Div.of_step ⟨_, step⟩ (ih bot)
    · refine ⟨fun u => ∃ n, xs n = u, ⟨0, rfl⟩, ?_⟩
      rintro _ ⟨n, rfl⟩
      exact .inr ⟨_, ⟨es n, path n⟩, n + 1, rfl⟩

end Silmaril.MLIRSSA.Ordered.Loops.Traces.Proofs
