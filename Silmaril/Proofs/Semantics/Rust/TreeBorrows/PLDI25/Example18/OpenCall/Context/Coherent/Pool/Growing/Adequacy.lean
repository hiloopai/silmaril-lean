module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Whole.EmptyMain.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Finite.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Fair.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Concurrent.Thms
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Selection

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Example18
open Example18.OpenCall (Program ResultRel)
open Example18.OpenCall.Context.Coherent
open Example18.OpenCall.Context.Coherent.Pool (Component Compatible)
open Example18.OpenCall.Context.Coherent.Pool.Growing
open Example18.OpenCall.Context.Whole.EmptyMain (local_replay)
open Example18.Entry.Interleaved.FinitePools
open Example18.Entry.Interleaved.FinitePools.Fork
open PhaseScheduler.Peer.Adapter (MatchesSchedule)

variable {target source : Program} {observe : ResultRel}
variable {slots : Nat → Component target source observe}

def simulation (compat : Compatible slots) :
    Fair.CompletingSimulation target source true where
  related := Related slots
  sourceGuard := fun _ => True
  after := fun _ _ => trivial
  step := by
    intro _ _ _ _ i _ held _ actual
    obtain ⟨n, r', s', run, next, smaller, kept⟩ := selected compat held actual
    refine ⟨n, r', s', run, next, fun h => (smaller h).1, ?_⟩
    intro j old omitted
    by_cases here : j = i
    · subst j
      have zero : n = 0 := by simpa using omitted
      exact ⟨Nat.le_of_lt (smaller zero).2, fun _ => (smaller zero).2⟩
    · rw [kept j old (.inl here)]
      exact ⟨Nat.le_refl _, fun h => (here h).elim⟩
  cover := by
    rintro r t s i held _ ⟨e, atS⟩
    have inRange := held.1.symm ▸ bound atS
    have found : ∃ a, t.threads[i]? = some a :=
      ⟨_, List.getElem?_eq_some_iff.mpr ⟨inRange, rfl⟩⟩
    obtain ⟨a, atT⟩ := found
    cases a with
    | inl a => exact .inl ⟨a, atT⟩
    | inr v =>
      obtain ⟨n, r', s', w, run, next, returned, _, _⟩ := finish compat held atT
      have positive : n ≠ 0 := by
        rintro rfl
        cases run
        rw [atS] at returned
        cases returned
      exact .inr ⟨rfl, v, w, n, r', s', atT, positive, run, returned, next⟩

theorem match_rounds (compat : Compatible slots)
    {r : Nat → Nat} {t s : Example18.Pool} (held : Related slots r t s)
    (run : Fair.Run target t) (fair : run.Fair) :
    ∃ matched : Fair.Run source s, matched.Fair ∧
      ∃ (index : Nat → Nat) (ranks : Nat → Nat → Nat), index 0 = 0 ∧ ranks 0 = r ∧
        (∀ n, Related slots (ranks n) (run.pool (index n)) (matched.pool n)) ∧
        ∀ n, index n < index (n + 1) ∧
          Fair.Segment (sp := source) run true (index n) (matched.pool n)
            (index (n + 1)) (matched.pool (n + 1)) (matched.schedule n) := by
  let sim := simulation (slots := slots) compat
  have seed : sim.related r t s := held
  exact Fair.match_completing_rounds sim seed trivial run fair

theorem match_steps (compat : Compatible slots) {r : Nat → Nat} {t s last : Example18.Pool}
    {schedule : List Nat} (held : Related slots r t s) (run : Finite.Steps target t schedule last) :
    ∃ js r' s', MatchesSchedule schedule js ∧ Finite.Steps source s js s' ∧ Related slots r' last s' := by
  induction run generalizing r s with
  | refl => exact ⟨[], r, s, .nil, .refl, held⟩
  | cons step _ ih =>
    obtain ⟨n, r', s', front, paired, _, _⟩ := selected compat held step
    obtain ⟨js, r'', s'', aligned, tail, endRel⟩ := ih paired
    exact ⟨_, r'', s'', .cons n aligned, Finite.append front tail, endRel⟩

theorem target_safe (compat : Compatible slots) {r : Nat → Nat} {t s : Example18.Pool}
    (held : Related slots r t s) : Finite.Safe target t := by
  intro _ _ run i e atT
  obtain ⟨_, _, _, _, _, here⟩ := match_steps compat held run
  obtain ⟨b, atS⟩ := source_at here atT
  have atSlot := here.2 i (.inl e) b atT atS
  cases atSlot with
  | ordinary slot =>
    obtain ⟨next, state, actual⟩ := ordinary_ready slot rfl
    exact ⟨[], _, empty_step_iff.mpr (.run atT actual)⟩
  | discard v w tail => exact ⟨[], _, discard_selected atT⟩
  | pending rank parent child => exact ⟨_, _, fork_selected atT⟩
  | replayFork replay ranks parent children => exact ⟨_, _, fork_selected atT⟩

theorem match_return (compat : Compatible slots) {r : Nat → Nat} {t s last : Example18.Pool}
    {schedule : List Nat} {i : Nat} {v : Source.Result}
    (held : Related slots r t s) (run : Finite.Steps target t schedule last)
    (found : last.threads[i]? = some (.inr v)) :
    ∃ js s' w, Finite.Steps source s js s' ∧ s'.threads[i]? = some (.inr w) ∧ observe v w := by
  obtain ⟨_, _, _, _, pre, atLast⟩ := match_steps compat held run
  obtain ⟨_, _, s', w, tail, _, atResult, seen, _⟩ := finish compat atLast found
  exact ⟨_, s', w, Finite.append pre (Finite.of_scheduled tail), atResult, seen⟩

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing
