module

public import Silmaril.Wasm.Execution.ForthEngine.Run.Examples.Branching.Defs
import Silmaril.Proofs.Wasm.Execution.ForthEngine.Run.Examples.Branching

/-! # A possible trap and a possible infinite run in the same store -/

public section
namespace Silmaril.Wasm.Execution.ForthEngine.Run.Examples.Branching

open Core Numerics

variable (P : Profile) {r : Result} {t : Store Unit}

theorem step_iff : Invoked P host 0 store t r ↔ t = store ∧ (r = status 0 ∨ r = .trap) :=
  Proofs.step_iff P

theorem step_ok : StepOK P host inst ⟨0⟩ 0 (· = store) :=
  Proofs.step_ok P

/-- Every budget permits a pause. A nonzero budget also permits a trap. -/
theorem run_iff (fuel : BitVec 32) :
    Entry.Finishes P host (invoke store 1 [.i32 fuel]) ⟨t, {}, r.toAdmin⟩ r ↔
      t = store ∧ (r = status 0 ∨ r = .trap ∧ fuel ≠ 0) :=
  Proofs.run_iff P fuel

/-- A trap is the only possible finite outcome of invoking drive. -/
theorem drive_iff :
    Entry.Finishes P host (invoke store 2 []) ⟨t, {}, r.toAdmin⟩ r ↔
      t = store ∧ r = .trap :=
  Proofs.drive_iff P

/-- Choosing zero at every poll gives a second behavior of the same invocation. -/
theorem drive_diverges : Diverges P host (invoke store 2 []) :=
  Proofs.drive_diverges P

end Silmaril.Wasm.Execution.ForthEngine.Run.Examples.Branching
