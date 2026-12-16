module

public import Silmaril.SSA.MLIR.SQLite.Thms

/-! Distinguishing tests for failed checks and unsafe rewrites. -/

namespace Silmaril.MLIR.SQLite

open Silmaril.SSA.SQLite
open Silmaril.SSA.SimpleProfiles (Grants Tree memory)

private def gr : Grants := ⟨[⟨64, 16⟩], [⟨64, 16⟩]⟩

/-- Distinct base pointers with the very same effective address. -/
example : (forward? gr .i32 4 0 64 68).isSome = true := by decide +kernel

/-- Partial alias, denied read and wrapped effective address. -/
example : (forward? gr .i32 4 0 64 69).isSome = false := by decide +kernel
example : (forward? ⟨[], gr.writes⟩ .i32 4 0 64 68).isSome = false := by decide +kernel
example : (forward? gr .i32 68 0 0xffffffffffffffff 67).isSome = false := by decide +kernel

/-- Inserting even a dead load before the branch would reject this input. -/
private def speculative : Body memory [i64] [] :=
  .effect (.load .i32 24) (.cons .here .nil) (.yield .nil)

example : ((run strLength 3 (.cons 0 .nil)).runMem gr (fun _ => 0)).isSome = true :=
  by decide +kernel

example : ((speculative.eval (.cons 0 .nil)).runMem gr (fun _ => 0)).isSome = false :=
  by decide +kernel

/-- Reusing a specialization for a different input can introduce the dead load. -/
example : ((run (specialize strLength (.cons 40 .nil)) 3 (.cons 0 .nil)).runMem gr
    (fun _ => 0)).isSome = false := by decide +kernel

/-- Two blocks suffice on null. On non-null the same budget reaches the
read but cannot reach the return. -/
example : run strLength 2 (.cons 0 .nil) = .done (some (.cons 0 .nil)) := rfl
example : run strLength 2 (.cons 40 .nil) =
    .ask (.load .i32 24) (40#64, ()) (fun _ => .done none) := rfl

/-- A helper that always records an event and changes state cannot be erased. -/
private def records : CallsABI.Model Nat Nat := fun _ =>
  ⟨fun _ _ => True, fun _ w tr _ w' => tr = [w] ∧ w' = w + 1⟩

example : (run mutexEnter 1 (.cons 256 .nil)).runCalls records 0 [0] (some .nil) 1 := by
  apply (mutexEnter_calls records 256 0 1 [0]).mpr
  exact ⟨0#32, True.intro, rfl, rfl⟩

example : ¬ (run mutexEnter 1 (.cons 256 .nil)).runCalls records 0 [] (some .nil) 0 := by
  intro h
  obtain ⟨_, _, event, _⟩ := (mutexEnter_calls records 256 0 0 []).mp h
  cases event

end Silmaril.MLIR.SQLite
