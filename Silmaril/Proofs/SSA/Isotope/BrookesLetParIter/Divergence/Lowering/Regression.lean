module

public import Silmaril.SSA.Isotope.BrookesLetParIter.Divergence.Lowering.Thms
public import Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Regression
import Silmaril.Semantics.Brookes.Divergence.Composition.Thms

public section

namespace Silmaril.Isotope.BrookesLetParIter.Divergence.Lowering.Regression

open Silmaril.Isotope.BrookesLetParIter.Regression (Γ β programDerivation program_completes
  writeDerivation)
open Silmaril.Semantics.Brookes.Divergence

/-- The load inside the returning loop can see the old cell before the parallel store. -/
theorem finite_return :
    (lower programDerivation PUnit.unit (PUnit.unit, (1 : Nat))).completed.completes
      (state 0 none) (state 1 none) ((), (0 : Nat)) := by
  rw [completed_lower programDerivation PUnit.unit (PUnit.unit, (1 : Nat))]
  exact program_completes

private def readLoop : Parallel.Derivation Instr Γ β
    (.iter rfl (.bv 0) (.inr LetParIter.hasCase (.op (.load true) .unit))) word :=
  .iter .bv (.inr (.op .unit))

private def reader (x : Nat) := lower readLoop PUnit.unit (PUnit.unit, x)
private def writer (x : Nat) := lower writeDerivation PUnit.unit (PUnit.unit, x)
def program (x : Nat) := lower (.par readLoop writeDerivation) PUnit.unit (PUnit.unit, x)

-- The four controls are before dispatching the load, at the load, after the
-- load, and at the right injection that restarts the loop.
private def cycleControl (x k : Nat) : (reader x).Control :=
  match k % 4 with
  | 0 => .inr ⟨x, .inl (.inl ())⟩
  | 1 => .inr ⟨x, .inl (.inr ⟨(), none⟩)⟩
  | 2 => .inr ⟨x, .inl (.inr ⟨(), some x⟩)⟩
  | _ => .inr ⟨x, .inr ⟨x, ()⟩⟩

private def cycleLabel (x k : Nat) : Label Store :=
  if k % 4 = 1 then .visible (state x none, state x none) else .silent

private theorem cycle_step (x k : Nat) :
    (reader x).machine.Steps (cycleControl x k) (cycleLabel x k) (cycleControl x (k + 1)) := by
  have next : (k + 1) % 4 = (k % 4 + 1) % 4 := by omega
  have phase : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
  rcases phase with h | h | h | h <;> simp [cycleControl, cycleLabel, next, h]
  · exact ⟨⟨x, .inl (.inr ⟨(), none⟩)⟩,
      ⟨.inl (.inr ⟨(), none⟩), ⟨.inr ⟨(), none⟩, ⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩
  · exact ⟨⟨x, .inl (.inr ⟨(), some x⟩)⟩,
      ⟨.inl (.inr ⟨(), some x⟩), ⟨.inr ⟨(), some x⟩,
        ⟨⟨(), some x⟩, ⟨some x, ⟨x, rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩
  · exact ⟨⟨x, .inr ⟨x, ()⟩⟩, ⟨.inr ⟨x, ()⟩, ⟨rfl, rfl⟩, rfl⟩, rfl⟩
  · exact ⟨⟨x, .inl (.inl ())⟩, ⟨rfl, rfl⟩, rfl⟩

private def readRun (x : Nat) :
    (reader x).machine.InfiniteRun (reader x).entry (state x none) where
  control
    | 0 => (reader x).entry
    | k + 1 => cycleControl x k
  store _ := state x none
  label
    | 0 => .silent
    | k + 1 => cycleLabel x k
  starts := rfl
  initialStore := rfl
  steps
    | 0 => ⟨rfl, rfl⟩
    | k + 1 => cycle_step x k
  realizes
    | 0 => rfl
    | k + 1 => by
      change (cycleLabel x k).Realizes (state x none) (state x none)
      unfold cycleLabel
      split <;> rfl

/-- The lowered parallel machine admits an infinite schedule of real loads.
The first load is visible in the raw word even though its store is unchanged. -/
theorem raw_infinite (x : Nat) :
    ∃ run : (program x).machine.InfiniteRun (program x).entry (state x none),
      run.Productive ∧ run.prefix 3 = [(state x none, state x none)] := by
  let run := (readRun x).mapControl
    (host := (program x).machine) (fun c => (c, (writer x).entry))
    (by
      intro c label c' h
      exact Machine.parallel_steps_iff.mpr (.inl ⟨h, rfl⟩))
  refine ⟨run, ?_, rfl⟩
  intro n
  refine ⟨4 * n + 2, by omega, (state x none, state x none), ?_⟩
  change cycleLabel x (4 * n + 1) = _
  have h : (4 * n + 1) % 4 = 1 := by omega
  simp [cycleLabel, h]

end Silmaril.Isotope.BrookesLetParIter.Divergence.Lowering.Regression
