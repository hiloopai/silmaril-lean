module

public import Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence.Composition.Regression
public import Silmaril.SSA.Isotope.LetParIter.Equations.Defs

public section

namespace Silmaril.Isotope.BrookesLetParIter.Divergence.Composition.Regression

open Silmaril.Semantics.Brookes
open Silmaril.Semantics.Brookes.Divergence

private def etaMachine {X : Type} (m : Machine Store X Nat) : Machine Store (X ⊕ (Σ _ : Nat, Unit)) Nat :=
  m.bind (Machine.indexed fun a => Machine.returning a) (fun a => ⟨a, ()⟩)

private theorem etaCompleted {X : Type} (m : Machine Store X Nat) (x : X) :
    (etaMachine m).completed (.inl x) = m.completed x := by
  rw [etaMachine, Machine.completed_bind]
  simp only [Machine.completed_indexed, Machine.completed_returning, Behavior.bind_ret]

private def projectControl {X : Type} {m : Machine Store X Nat} {x : X} {s : Store}
    (run : (etaMachine m).InfiniteRun (.inl x) s) (n : Nat) : X :=
  (run.control n).elim id (fun _ => x)

private theorem inFirst {X : Type} {m : Machine Store X Nat} {x : X} {s : Store}
    (run : (etaMachine m).InfiniteRun (.inl x) s) (n : Nat) :
    run.control n = .inl (projectControl run n) := by
  cases hc : run.control n with
  | inl y => simp [projectControl, hc]
  | inr y =>
    have hs := run.steps n
    rw [hc] at hs
    exact (show False from hs).elim

private def projectRun {X : Type} {m : Machine Store X Nat} {x : X} {s : Store}
    (run : (etaMachine m).InfiniteRun (.inl x) s) : m.InfiniteRun x s where
  control := projectControl run
  store := run.store
  label := run.label
  starts := by simp [projectControl, run.starts]
  initialStore := run.initialStore
  steps n := by
    have hs := run.steps n
    rw [inFirst run n, inFirst run (n + 1)] at hs
    exact Machine.bind_steps_left_iff.mp hs
  realizes := run.realizes

private theorem projectPrefix {X : Type} {m : Machine Store X Nat} {x : X} {s : Store}
    (run : (etaMachine m).InfiniteRun (.inl x) s) (n : Nat) :
    (projectRun run).prefix n = run.prefix n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Machine.InfiniteRun.prefix, ih]; rfl

private def liftRun {X : Type} {m : Machine Store X Nat} {x : X} {s : Store}
    (run : m.InfiniteRun x s) : (etaMachine m).InfiniteRun (.inl x) s :=
  run.mapControl Sum.inl (by
    intro _ _ _ hs
    exact Machine.bind_steps_left_iff.mpr hs)

private theorem liftPrefix {X : Type} {m : Machine Store X Nat} {x : X} {s : Store}
    (run : m.InfiniteRun x s) (n : Nat) : (liftRun run).prefix n = run.prefix n :=
  run.prefix_mapControl _ _ n

private theorem etaObservations {X : Type} (m : Machine Store X Nat) (x : X) :
    (etaMachine m).ObservationsLE (.inl x) m x ∧ m.ObservationsLE x (etaMachine m) (.inl x) := by
  constructor
  · refine ⟨fun _ _ h => etaCompleted m x ▸ h, ?_, ?_⟩
    · rintro s _ ⟨run, productive, h⟩
      exact ⟨projectRun run, productive, fun trace => by
        simpa only [projectPrefix] using h trace⟩
    · rintro s _ ⟨run, n, h, silent⟩
      exact ⟨projectRun run, n, (projectPrefix run n).trans h, silent⟩
  · refine ⟨fun _ _ h => (etaCompleted m x).symm ▸ h, ?_, ?_⟩
    · rintro s _ ⟨run, productive, h⟩
      exact ⟨liftRun run, productive, fun trace => by
        simpa only [liftPrefix] using h trace⟩
    · rintro s _ ⟨run, n, h, silent⟩
      exact ⟨liftRun run, n, (liftPrefix run n).trans h, silent⟩

def etaLoop (input : Nat) := etaMachine (loop true input)

/-- The tested endpoints are related by the generated typed let-eta rule. -/
theorem loop_letEta_generated :
    LetParIter.Equiv (⊥ : Bool) .nil
      (.let₁ (loopDerivation true) LetParIter.Typing.newest) (loopDerivation true) :=
  .letEta _

theorem etaLoop_agrees (input : Nat) :
    (etaLoop input).completed (.inl (.inl ())) =
      LetParIter.denote (ε := Bool) pairing
        (.let₁ (loopDerivation true) LetParIter.Typing.newest) PUnit.unit (PUnit.unit, input) := by
  rw [etaLoop, etaCompleted, loop_agrees]
  change _ = (LetParIter.denote (ε := Bool) pairing (loopDerivation true) _ _).bind Behavior.ret
  rw [Behavior.bind_ret]

/-- This instance of let-eta preserves all three kinds of positive machine
observation, including all raw productive prefix families. -/
theorem loop_letEta_observations (input : Nat) :
    (etaLoop input).ObservationsLE (.inl (.inl ())) (loop true input) (.inl ()) ∧
      (loop true input).ObservationsLE (.inl ()) (etaLoop input) (.inl (.inl ())) :=
  etaObservations _ _

end Silmaril.Isotope.BrookesLetParIter.Divergence.Composition.Regression
