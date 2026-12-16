module

public import Silmaril.Calculi.MLIRSSA.Ordered.Loops.Traces.Examples.Thms
meta import Silmaril.Calculi.MLIRSSA.Ordered.Loops.Traces.Examples.Defs

/-! # Clients of the ordered trace API -/

namespace Silmaril.MLIRSSA.Ordered.Loops.Traces

open Silmaril.MLIR.MemRef (Word Buffer)
open Ordered.Examples (inputs)

/-- Sample an actual store before each reply. All requests of this
block are stores. The initial cell has value zero. -/
private def sample : Nat → Config (Stores.model 3) [] → List Word
  | 0, _ => []
  | n + 1, q =>
      match poll 8 q with
      | .inl (.ask a k) =>
          let before : Buffer 3 := a.2.2
          before.cell 1 :: sample n (k (respond (memory 3) a))
      | _ => []

private def cellTrace (i : Fin 2) :=
  sample 4 (start (Stores.model 3) (Stores.code 3) (Stores.input i 9 1) ⟨fun _ => 0⟩)

#guard cellTrace 1 == [0, 9, 9, 9]
#guard cellTrace 0 == [0]
#guard (poll 9 (Nested.initial 0)).isRight
#guard (poll 10 (Nested.initial 0)).isLeft
#guard (poll 100 (Nested.initial 1)).isRight

example (o : Observation Boundary.model []) :
    treeObserves (target Boundary.model (lower (Boundary.code false)) .unit ()) o ↔
      o = .after [] (.blocked (Restart.request false)) :=
  (lower_iff _ _ _ _ o).trans (Restart.blocked o)

example : InfiniteTrace Moves (Nested.initial 1) :=
  (lower_div_iff _ _ _ _).1 (SSA.Sys.Div.of_bot Nested.lower_bot)

example {n : Nat} (w : Word) (i : Fin n) (s : Buffer n) (o : Observation (Stores.model n) []) :
    treeObserves (target (Stores.model n) (lower (Stores.code n)) (Stores.input 1 w i) s) o ↔
      o = .forever (Stores.writes w i s) :=
  deterministic_iff (Stores.repeated w i s) o

example {n : Nat} (w : Word) (i : Fin n) (s : Buffer n) (o : Observation (Stores.faulty n) []) :
    treeObserves (target (Stores.faulty n) (lower (Fill.code n)) (inputs w i) s) o ↔
      o = .after (Stores.faultTrace w i s) (.returned (.inl (i, Fill.put w i s))) :=
  deterministic_iff (Stores.fault w i s) o

end Silmaril.MLIRSSA.Ordered.Loops.Traces
