module

public import Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence.Generators.Observations

@[expose] public section

namespace Silmaril.Isotope.BrookesLetParIter.Divergence.Generators

open Silmaril.Logic.BrookesSC
open Silmaril.Semantics.Brookes
open Silmaril.Semantics.Brookes.Divergence

private abbrev Control := FoldedControl × BodyControl

private def parallelMachine (input : Nat) := foldedMachine.parallel (writerMachine input)

private def bodyControl (x : BodyControl) : FoldedControl := .inr ⟨(), x⟩
private def acquire := bodyControl (.inl none)
private def acquired := bodyControl (.inl (some ()))
private def release := bodyControl (.inr none)
private def released := bodyControl (.inr (some ()))

private theorem left {input : Nat} {x y : FoldedControl} {l : Label Store} (c : BodyControl)
    (h : foldedMachine.Steps x l y) : (parallelMachine input).Steps (x, c) l (y, c) :=
  Machine.parallel_steps_iff.mpr (.inl ⟨h, rfl⟩)

private theorem right {input : Nat} {x y : BodyControl} {l : Label Store} (c : FoldedControl)
    (h : (writerMachine input).Steps x l y) : (parallelMachine input).Steps (c, x) l (c, y) :=
  Machine.parallel_steps_iff.mpr (.inr ⟨h, rfl⟩)

private theorem store_edge (thread : Bool) (old new : Nat) (owner : Option Bool) :
    Concrete.Store.step (.store thread .scAtomic () new) (state old owner) =
      some ((), state new owner) := by
  change some ((), {state old owner with memory := Function.update (fun _ => old) () new}) = _
  congr 2

private theorem acquire_edge (x : Nat) :
    Concrete.Store.step (.acquire false ()) (state x none) = some ((), state x (some false)) := by
  change some ((), {state x none with owner := Function.update (fun _ => none) () (some false)}) = _
  congr 2

private theorem release_edge (thread : Bool) (x : Nat) :
    Concrete.Store.step (.release thread ()) (state x (some thread)) = some ((), state x none) := by
  cases thread <;> rfl

/-- At the acquire control, a mutex owned by the writer disables every step
of the loop branch, including silent steps. -/
theorem acquire_blocks (x : Nat) (label : Label Store) (next : FoldedControl) (t : Store)
    (step : foldedMachine.Steps (.inr ⟨(), .inl none⟩) label next) :
    ¬label.Realizes (state x (some true)) t := by
  obtain ⟨_, ⟨_, ⟨_, ⟨_, h, _⟩, _⟩, _⟩, _⟩ := step
  cases label with
  | silent => exact h.elim
  | visible edge =>
    rcases edge with ⟨s, s'⟩
    intro realized
    change (s, s') = (state x (some true), t) at realized
    cases realized
    change (none : Option (Unit × Store)) = some ((), t) at h
    cases h

private def cycleControl (n : Nat) : FoldedControl :=
  match n % 4 with
  | 0 => acquire
  | 1 => acquired
  | 2 => release
  | _ => released

private def cycleStore (x n : Nat) : Store :=
  state x (if n % 4 = 0 then none else if n % 4 = 3 then none else some false)

private def cycleLabel (x n : Nat) : Label Store :=
  if n % 2 = 0 then .visible (cycleStore x n, cycleStore x (n + 1)) else .silent

private theorem cycle_step (x n : Nat) :
    foldedMachine.Steps (cycleControl n) (cycleLabel x n) (cycleControl (n + 1)) ∧
    (cycleLabel x n).Realizes (cycleStore x n) (cycleStore x (n + 1)) := by
  have mod : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  rcases mod with h | h | h | h
  · have hn : (n + 1) % 4 = 1 := by omega
    have hp : n % 2 = 0 := by omega
    simp only [cycleControl, cycleLabel, cycleStore, h, hn, hp, ↓reduceIte, Nat.reduceEqDiff]
    exact ⟨⟨⟨(), .inl (some ())⟩,
      ⟨.inl (some ()), ⟨some (), ⟨(), acquire_edge x, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩
  · have hn : (n + 1) % 4 = 2 := by omega
    have hp : n % 2 = 1 := by omega
    simp only [cycleControl, cycleLabel, cycleStore, h, hn, hp, ↓reduceIte, Nat.reduceEqDiff]
    exact ⟨⟨⟨(), .inr none⟩, ⟨.inr none, ⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩
  · have hn : (n + 1) % 4 = 3 := by omega
    have hp : n % 2 = 0 := by omega
    simp only [cycleControl, cycleLabel, cycleStore, h, hn, hp, ↓reduceIte, Nat.reduceEqDiff]
    exact ⟨⟨⟨(), .inr (some ())⟩,
      ⟨.inr (some ()), ⟨some (), ⟨(), release_edge false x, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩
  · have hn : (n + 1) % 4 = 0 := by omega
    have hp : n % 2 = 1 := by omega
    simp only [cycleControl, cycleLabel, cycleStore, h, hn, hp, ↓reduceIte, Nat.reduceEqDiff]
    exact ⟨⟨⟨(), .inl none⟩, ⟨rfl, rfl⟩, rfl⟩, rfl⟩

private def cycle (input x : Nat) (peer : BodyControl) :
    (parallelMachine input).InfiniteRun (acquire, peer) (state x none) where
  control n := (cycleControl n, peer)
  store := cycleStore x
  label := cycleLabel x
  starts := rfl
  initialStore := rfl
  steps n := left peer (cycle_step x n).1
  realizes n := (cycle_step x n).2

private theorem cycle_productive (input x : Nat) (peer : BodyControl) :
    (cycle input x peer).Productive := by
  intro n
  refine ⟨2 * n, by omega, (cycleStore x (2 * n), cycleStore x (2 * n + 1)), ?_⟩
  have hp : (2 * n) % 2 = 0 := by omega
  change cycleLabel x (2 * n) = _
  simp [cycleLabel, hp]

private def prepend {input : Nat} {c d : Control} {s t : Store} {l : Label Store}
    (step : (parallelMachine input).Steps c l d) (realizes : l.Realizes s t)
    (run : (parallelMachine input).InfiniteRun d t) : (parallelMachine input).InfiniteRun c s where
  control | 0 => c | n + 1 => run.control n
  store | 0 => s | n + 1 => run.store n
  label | 0 => l | n + 1 => run.label n
  starts := rfl
  initialStore := rfl
  steps
    | 0 => by
      change (parallelMachine input).Steps c l (run.control 0)
      rw [run.starts]
      exact step
    | n + 1 => run.steps n
  realizes
    | 0 => by
      change l.Realizes s (run.store 0)
      rw [run.initialStore]
      exact realizes
    | n + 1 => run.realizes n

private def entry : Control := (.inl (.inl none), .inl none)

private def seedPrefix {input x : Nat} {owner : Option Bool} {peer : BodyControl}
    (run : (parallelMachine input).InfiniteRun (acquire, peer) (state x owner)) :
    (parallelMachine input).InfiniteRun (.inl (.inl none), peer) (state x owner) :=
  let s := state x owner
  prepend (l := .visible (s, s))
    (left _ ⟨.inl (some x), ⟨some x, ⟨x, rfl, rfl⟩, rfl⟩, rfl⟩) rfl <|
  prepend (l := .silent)
    (left _ ⟨.inr ⟨x, none⟩, ⟨rfl, rfl⟩, rfl⟩) (s := s) rfl <|
  prepend (l := .visible (s, s))
    (left _ ⟨.inr ⟨x, some ()⟩,
      ⟨⟨x, some ()⟩, ⟨some (), ⟨(), store_edge false x x owner, rfl⟩, rfl⟩, rfl⟩, rfl⟩) rfl <|
  prepend (l := .silent)
    (left _ ⟨rfl, rfl⟩) (s := s) rfl run

private def writerPrefix (input x : Nat) :
    (parallelMachine input).InfiniteRun (acquire, .inl none) (state x (some true)) :=
  let old := state x (some true)
  let new := state input (some true)
  let free := state input none
  prepend (l := .visible (old, new))
    (right acquire ⟨some (), ⟨(), store_edge true x input (some true), rfl⟩, rfl⟩) rfl <|
  prepend (l := .silent) (right acquire ⟨rfl, rfl⟩) (s := new) rfl <|
  prepend (l := .visible (new, free))
    (right acquire ⟨some (), ⟨(), release_edge true input, rfl⟩, rfl⟩) rfl <|
  cycle input input (.inr (some ()))

/-- Starting with a free mutex, the loop can keep the writer at its initial
control forever while producing visible mutex edges. -/
theorem writer_starves (input x : Nat) :
    ∃ run : (foldedMachine.parallel (writerMachine input)).InfiniteRun
      (.inl (.inl none), .inl none) (state x none),
      run.Productive ∧ (∀ n, (run.control n).2 = .inl none) ∧
      run.prefix 5 =
        [(state x none, state x none), (state x none, state x none),
          (state x none, state x (some false))] := by
  refine ⟨seedPrefix (cycle input x (.inl none)), ?_, ?_, rfl⟩
  · intro n
    obtain ⟨k, hk, edge, he⟩ := cycle_productive input x (.inl none) n
    exact ⟨k + 4, by omega, edge, he⟩
  · intro n
    rcases n with _ | _ | _ | _ | n <;> rfl

/-- From the same free initial store, the writer can take the first step.
When the words differ, its edge differs from the first seed read. -/
theorem writer_goes_first (input x : Nat) :
    ∃ prefixes, (foldedMachine.parallel (writerMachine input)).Productive
      (.inl (.inl none), .inl none) (state x none) prefixes ∧
      prefixes [(state x none, state input none)] := by
  let run : (parallelMachine input).InfiniteRun entry (state x none) :=
    prepend (l := .visible (state x none, state input none))
      (right (.inl (.inl none)) ⟨some (), ⟨(), store_edge true x input none, rfl⟩, rfl⟩) rfl
      (seedPrefix (cycle input input (.inl (some ()))))
  refine ⟨fun w => ∃ n, run.prefix n = w, ⟨run, ?_, fun _ => Iff.rfl⟩, 1, rfl⟩
  intro n
  obtain ⟨k, hk, edge, he⟩ := cycle_productive input input (.inl (some ())) n
  exact ⟨k + 5, by omega, edge, he⟩

/-- Starting with the writer holding the mutex, a schedule can run the seed,
then schedule the writer's store and release, then start the acquire loop. -/
theorem writer_unblocks (input x : Nat) :
    ∃ prefixes,
      (foldedMachine.parallel (writerMachine input)).Productive
        (.inl (.inl none), .inl none) (state x (some true)) prefixes ∧
      (unfoldedMachine.parallel (writerMachine input)).Productive
        (.inl (.inl none), .inl none) (state x (some true)) prefixes ∧
      prefixes [(state x (some true), state x (some true)), (state x (some true), state x (some true)),
        (state x (some true), state input (some true)), (state input (some true), state input none),
        (state input none, state input (some false))] := by
  let run := seedPrefix (writerPrefix input x)
  have productive : run.Productive := by
    intro n
    obtain ⟨k, hk, edge, he⟩ := cycle_productive input input (.inr (some ())) n
    exact ⟨k + 7, by omega, edge, he⟩
  let prefixes := fun w => ∃ n, run.prefix n = w
  have observed : (parallelMachine input).Productive entry (state x (some true)) prefixes :=
    ⟨run, productive, fun _ => Iff.rfl⟩
  exact ⟨prefixes, observed, ((iterFixpoint_writer_observations input).1).2.1 _ _ observed, 8, rfl⟩

end Silmaril.Isotope.BrookesLetParIter.Divergence.Generators
