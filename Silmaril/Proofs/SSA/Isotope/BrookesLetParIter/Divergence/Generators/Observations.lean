module

public import Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence.Generators.Fixpoint
public import Silmaril.Semantics.Brookes.Divergence.Context.Defs

@[expose] public section

namespace Silmaril.Isotope.BrookesLetParIter.Divergence.Generators

open Silmaril.Semantics.Brookes
open Silmaril.Semantics.Brookes.Divergence

/-- Forget whether a body invocation is the scrutinee of the outer case or
already inside the resumed feedback machine. -/
private def erase : UnfoldedControl → FoldedControl
  | .inl seed => .inl seed
  | .inr (.inl first) => .inr ⟨(), first⟩
  | .inr (.inr rest) => .inr rest

private theorem step_iff (u : UnfoldedControl) (label : Label Store) (f' : FoldedControl) :
    foldedMachine.Steps (erase u) label f' ↔
      ∃ u', unfoldedMachine.Steps u label u' ∧ erase u' = f' := by
  cases u with
  | inl x =>
    cases h : seedMachine.inspect x with
    | inl a =>
      cases a
      simp only [foldedMachine, unfoldedMachine, evalIterMachines, Machine.iterateMachines,
        Machine.Steps, Machine.bind, erase, h, Round.pure, and_assoc]
      constructor
      · rintro ⟨hl, rfl⟩
        exact ⟨_, hl, rfl, rfl⟩
      · rintro ⟨_, hl, rfl, eq⟩
        exact ⟨hl, eq.symm⟩
    | inr r =>
      simp only [foldedMachine, unfoldedMachine, evalIterMachines, Machine.iterateMachines,
        Machine.Steps, Machine.bind, erase, h, Round.map]
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨.inl y, ⟨y, hy, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨y, hy, rfl⟩, eq⟩
        exact ⟨y, hy, eq⟩
  | inr u =>
    rcases u with x | ⟨a, x⟩
    · cases h : bodyMachine.inspect x with
      | inl a =>
        cases a
        simp only [foldedMachine, unfoldedMachine, evalIterMachines, Machine.iterateMachines,
          Machine.Steps, Machine.bind, Machine.feedback, erase, h, roundMachine, Sum.map_inl,
          Sum.map_inr, Round.map, Round.pure, and_assoc]
        constructor
        · rintro ⟨_, hl, rfl, rfl⟩
          exact ⟨_, ⟨_, hl, rfl, rfl⟩, rfl⟩
        · rintro ⟨_, ⟨_, hl, rfl, rfl⟩, eq⟩
          exact ⟨_, hl, rfl, eq⟩
      | inr r =>
        simp only [foldedMachine, unfoldedMachine, evalIterMachines, Machine.iterateMachines,
          Machine.Steps, Machine.bind, Machine.feedback, erase, h, roundMachine, Sum.map_inr,
          id_eq, Round.map]
        constructor
        · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
          exact ⟨.inr (.inl y), ⟨_, ⟨y, hy, rfl⟩, rfl⟩, rfl⟩
        · rintro ⟨_, ⟨_, ⟨y, hy, rfl⟩, rfl⟩, eq⟩
          exact ⟨⟨(), y⟩, ⟨y, hy, rfl⟩, eq⟩
    · cases a
      cases h : bodyMachine.inspect x with
      | inl a =>
        cases a
        simp only [foldedMachine, unfoldedMachine, evalIterMachines, Machine.iterateMachines,
          Machine.Steps, Machine.bind, Machine.feedback, erase, h, roundMachine, Sum.map_inl,
          Sum.map_inr, Round.map, Round.pure, and_assoc]
        constructor
        · rintro ⟨_, hl, rfl, rfl⟩
          exact ⟨_, ⟨_, ⟨_, hl, rfl, rfl⟩, rfl⟩, rfl⟩
        · rintro ⟨_, ⟨_, ⟨_, hl, rfl, rfl⟩, rfl⟩, eq⟩
          exact ⟨_, hl, rfl, eq⟩
      | inr r =>
        simp only [foldedMachine, unfoldedMachine, evalIterMachines, Machine.iterateMachines,
          Machine.Steps, Machine.bind, Machine.feedback, erase, h, roundMachine, Sum.map_inr,
          id_eq, Round.map]
        constructor
        · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
          exact ⟨.inr (.inr ⟨(), y⟩), ⟨_, ⟨_, ⟨y, hy, rfl⟩, rfl⟩, rfl⟩, rfl⟩
        · rintro ⟨_, ⟨_, ⟨_, ⟨y, hy, rfl⟩, rfl⟩, rfl⟩, eq⟩
          exact ⟨⟨(), y⟩, ⟨y, hy, rfl⟩, eq⟩

private def erasePair : UnfoldedControl × BodyControl → FoldedControl × BodyControl :=
  fun p => (erase p.1, p.2)

private theorem par_step_iff (input : Nat) (u : UnfoldedControl × BodyControl)
    (label : Label Store) (f' : FoldedControl × BodyControl) :
    (foldedMachine.parallel (writerMachine input)).Steps (erasePair u) label f' ↔
      ∃ u', (unfoldedMachine.parallel (writerMachine input)).Steps u label u' ∧
        erasePair u' = f' := by
  rw [Machine.parallel_steps_iff]
  constructor
  · rintro (⟨h, hr⟩ | ⟨h, hl⟩)
    · obtain ⟨u', hu, he⟩ := (step_iff u.1 label f'.1).mp h
      exact ⟨(u', u.2), Machine.parallel_steps_iff.mpr (.inl ⟨hu, rfl⟩), Prod.ext he hr.symm⟩
    · exact ⟨(u.1, f'.2), Machine.parallel_steps_iff.mpr (.inr ⟨h, rfl⟩), Prod.ext hl.symm rfl⟩
  · rintro ⟨u', hu, rfl⟩
    rcases Machine.parallel_steps_iff.mp hu with ⟨h, hr⟩ | ⟨h, hl⟩
    · exact .inl ⟨(step_iff u.1 label (erase u'.1)).mpr ⟨u'.1, h, rfl⟩, hr⟩
    · exact .inr ⟨h, congrArg erase hl⟩

/-- Each step of a folded run lifts from the current unfolding control. The
chosen lift threads the original labels and stores through the whole run. -/
private theorem compare {U F A : Type} (unfolded : Machine Store U A)
    (folded : Machine Store F A) (erase : U → F) (u : U)
    (completed : unfolded.completed u = folded.completed (erase u))
    (step : ∀ u label f', folded.Steps (erase u) label f' ↔
      ∃ u', unfolded.Steps u label u' ∧ erase u' = f') :
    folded.ObservationsLE (erase u) unfolded u ∧ unfolded.ObservationsLE u folded (erase u) := by
  have lift (s : Store) (run : folded.InfiniteRun (erase u) s) :
      ∃ lifted : unfolded.InfiniteRun u s, (∀ n, lifted.prefix n = run.prefix n) ∧
        lifted.label = run.label := by
    classical
    let next (n : Nat) (c : { c : U // erase c = run.control n }) :=
      (step c.val (run.label n) (run.control (n + 1))).mp (c.property.symm ▸ run.steps n)
    let controls (n : Nat) : { c : U // erase c = run.control n } :=
      Nat.rec ⟨u, run.starts.symm⟩
        (fun n c => ⟨(next n c).choose, (next n c).choose_spec.2⟩) n
    let lifted : unfolded.InfiniteRun u s :=
      { control := fun n => (controls n).val
        store := run.store
        label := run.label
        starts := rfl
        initialStore := run.initialStore
        steps := fun n => (next n (controls n)).choose_spec.1
        realizes := run.realizes }
    refine ⟨lifted, ?_, rfl⟩
    intro n
    induction n with
    | zero => rfl
    | succ n ih => simp only [Machine.InfiniteRun.prefix, ih]; rfl
  have project (s : Store) (run : unfolded.InfiniteRun u s) :
      ∃ projected : folded.InfiniteRun (erase u) s, (∀ n, projected.prefix n = run.prefix n) ∧
        projected.label = run.label := by
    let preserve ⦃a l b⦄ (h : unfolded.Steps a l b) : folded.Steps (erase a) l (erase b) :=
      (step a l (erase b)).mpr ⟨b, h, rfl⟩
    exact ⟨run.mapControl erase preserve, run.prefix_mapControl erase preserve, rfl⟩
  constructor
  · refine ⟨fun _ _ h => completed.symm ▸ h, ?_, ?_⟩
    · rintro s _ ⟨run, hp, hist⟩
      obtain ⟨r, prefixesEq, labels⟩ := lift s run
      exact ⟨r, by simpa only [Machine.InfiniteRun.Productive, labels] using hp, fun w => by simpa only [prefixesEq] using hist w⟩
    · rintro s _ ⟨run, n, hist, hs⟩
      obtain ⟨r, prefixesEq, labels⟩ := lift s run
      exact ⟨r, n, (prefixesEq n).trans hist, labels.symm ▸ hs⟩
  · refine ⟨fun _ _ h => completed ▸ h, ?_, ?_⟩
    · rintro s _ ⟨run, hp, hist⟩
      obtain ⟨r, prefixesEq, labels⟩ := project s run
      exact ⟨r, by simpa only [Machine.InfiniteRun.Productive, labels] using hp, fun w => by simpa only [prefixesEq] using hist w⟩
    · rintro s _ ⟨run, n, hist, hs⟩
      obtain ⟨r, prefixesEq, labels⟩ := project s run
      exact ⟨r, n, (prefixesEq n).trans hist, labels.symm ▸ hs⟩

theorem iterFixpoint_observations :
    foldedMachine.ObservationsLE (.inl (.inl none)) unfoldedMachine (.inl (.inl none)) ∧
    unfoldedMachine.ObservationsLE (.inl (.inl none)) foldedMachine (.inl (.inl none)) :=
  compare unfoldedMachine foldedMachine erase (.inl (.inl none)) sameCompleted.symm step_iff

theorem iterFixpoint_writer_observations (input : Nat) :
    let ctx : ParallelContext Store Unit (Unit × Unit) :=
      .parLeft (writerMachine input) (.inl none) .hole
    let p := ctx.plug foldedMachine
    let q := ctx.plug unfoldedMachine
    let f := ctx.start (.inl (.inl none) : FoldedControl)
    let u := ctx.start (.inl (.inl none) : UnfoldedControl)
    p.ObservationsLE f q u ∧ q.ObservationsLE u p f := by
  simp only [ParallelContext.plug, ParallelContext.start]
  refine compare _ _ erasePair (.inl (.inl none), .inl none) ?_ (par_step_iff input)
  rw [Machine.completed_parallel, Machine.completed_parallel]
  exact congrArg (fun b => b.parallel ((writerMachine input).completed (.inl none))) sameCompleted.symm

end Silmaril.Isotope.BrookesLetParIter.Divergence.Generators
