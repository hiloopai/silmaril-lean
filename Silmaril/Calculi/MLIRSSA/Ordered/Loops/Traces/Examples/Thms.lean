module

public import Silmaril.Calculi.MLIRSSA.Ordered.Loops.Traces.Examples.Defs
import Silmaril.Proofs.Calculi.MLIRSSA.Ordered.Loops.Traces.Examples.Control
import Silmaril.Proofs.Calculi.MLIRSSA.Ordered.Loops.Traces.Examples.Stores

/-! # What a finite-result comparison misses -/

public section

namespace Silmaril.MLIRSSA.Ordered.Loops.Traces

namespace Restart

open Boundary (model code)

theorem blocked (o : Observation model []) :
    observes (initial false) o ↔ o = .after [] (.blocked (request false)) :=
  Proofs.blocked o

theorem restarts : observes (initial true) (.forever fun _ => event) :=
  Proofs.restarts

/-- The same two typed terms have equal finite interpretations
(`Boundary.finite_eq`). Complete observations separate them. -/
theorem distinguished :
    treeObserves (target model (lower (code false)) .unit ()) ≠
      treeObserves (target model (lower (code true)) .unit ()) :=
  Proofs.distinguished

end Restart

namespace Nested

open Boundary (model)

/-- Selector zero exits both loops. -/
theorem exits : First (initial 0) (.done (.inr (.nil, ()))) :=
  (first_iff_poll _ _).2 ⟨10, rfl⟩

/-- Selector one stays inside the first activation of the outer loop. -/
theorem silent : Silent (initial 1) :=
  Proofs.silent

theorem lower_bot : target model (lower code) (input 1) () = ⊥ :=
  (lower_start code (input 1) ()).trans ((silent_iff _).2 silent)

theorem no_outer_transition :
    activation model (run model body) ((input 1).1, ()) = ∅ :=
  Proofs.no_outer_transition

end Nested

namespace Stores

open Silmaril.MLIR.MemRef (Word Buffer)
open Ordered.Examples (inputs)

variable {n : Nat} (w : Word) (i : Fin n) (s : Buffer n)

theorem repeated :
    observes (start (model n) (code n) (input 1 w i) s) (.forever (writes w i s)) :=
  Proofs.repeated w i s

theorem once :
    observes (start (model n) (code n) (input 0 w i) s)
      (.after [write w i s] (.returned (.inr (.nil, Fill.put w i s)))) :=
  Proofs.once w i s

theorem fault :
    observes (start (faulty n) (Fill.code n) (inputs w i) s)
      (.after (faultTrace w i s) (.returned (.inl (i, Fill.put w i s)))) :=
  Proofs.fault w i s

end Stores
end Silmaril.MLIRSSA.Ordered.Loops.Traces
