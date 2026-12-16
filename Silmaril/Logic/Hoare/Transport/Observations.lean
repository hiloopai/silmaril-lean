module

public import Silmaril.Logic.Hoare.Transport.Pullback
public import Silmaril.Logic.Hoare.Typed.Runs.Thms

/-! # The maximal-run observations tested by the two Hoare judgments -/

@[expose] public section

namespace Silmaril.Logic.Hoare.Transport

open Silmaril.Semantics.Operational

/-- Keep projected returns and traps. Divergence, blocking and stuck
are indistinguishable to these two judgments: all three are permitted
by partial correctness and forbidden by total correctness. -/
def terminalView {E X Y : Type*} (ret : Y → X) : RunObservation E Y → Option (Outcome X)
  | .finite _ (.terminal o) => some (o.map ret)
  | _ => none

end Silmaril.Logic.Hoare.Transport
