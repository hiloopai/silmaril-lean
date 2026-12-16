module

public import Silmaril.Calculi.MLIRSSA.Ordered.Loops.Traces.Correspondence
public import Silmaril.SSA.Krishnaswami.Run.Sys.Thms

/-! # Divergence before and after hiding internal control steps -/

@[expose] public section

namespace Silmaril.MLIRSSA.Ordered.Loops.Traces

open Silmaril.SSA.RVSDG (Dialect)

variable {V : Type} {D : Dialect.{0,0} V PUnit} {M : Model D} {b : Row V}

/-- One raw MLIR transition. A terminal answer and a disabled request
both have no successor. There is no stuttering rule. -/
def Moves (q q' : Config M b) : Prop :=
  match advance q with
  | .inr r => r = q'
  | .inl (.done _) => False
  | .inl (.ask a k) => ∃ r ∈ allowed M a, k r = q'

/-- Neel Krishnaswami's system with the admitted tree steps and no
environment moves. `SSA.Sys.Div` counts both bottom and infinite runs. -/
def system (M : Model D) (b : Row V) : SSA.Sys (Behavior M b) where
  step := (treeLTS M (Result M b)).UnlabelledTr
  move _ _ _ := False
  bot t := t = ⊥

end Silmaril.MLIRSSA.Ordered.Loops.Traces
